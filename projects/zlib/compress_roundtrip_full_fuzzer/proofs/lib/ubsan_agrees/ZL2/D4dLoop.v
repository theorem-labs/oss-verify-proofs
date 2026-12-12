(** * ZL2.D4dLoop —        D4d: a harness deflate step ends, its codes pass, its stall guard never trips.

    OWNER: g-residue (          ;           s1, D4d). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    [rt_dstep] is ZL2/RtLoop's [dstep_only] (RtGlueIface r3) with deflate's call [rt_dcall] on the RT model: the
    unread input handed to deflate() each time, the room, the flush; the bytes taken and written read off the
    state.  [loop_ends] (section [Loop]): for any invariant [Inv] whose calls meet D4dCall2's premises, keep [Inv],
    take input only from the front, pay every byte from the room, and fill the room whenever they leave input
    (or, at Z_FINISH, whenever they do not end the stream), a step from an [Inv] state ends in DXBreak or DXEnd,
    never RAb and never out of fuel.  Each class's invariant meets these premises in D4dClass. *)

From Stdlib Require Import ZArith List Lia Bool Arith Wf_nat.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.CresChain plain_halts.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.SwWin plain_halts.SwFill plain_halts.SwEv plain_halts.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.D4dRank plain_halts.ZL2.D4dTrip plain_halts.ZL2.D4dStored ubsan_agrees.ZL2.D4dCall ubsan_agrees.ZL2.D4dCall2 plain_halts.ZL2.RtLoop.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. deflate() always answers *)

Lemma trailer_ret : forall s, exists c t, deflate_trailer s = DfRet c t.
Proof. intros s. unfold deflate_trailer. cbv zeta. eexists; eexists; reflexivity. Qed.

Lemma run_ret : forall f s, exists c t, deflate_run f s = DfRet c t.
Proof.
  intros f s. unfold deflate_run. cbv zeta.
  destruct (_ || _ || _); [|destruct (negb _); [eexists; eexists; reflexivity|];
                             destruct (Z.leb _ 0); [eexists; eexists; reflexivity | apply trailer_ret]].
  destruct (dispatch f s) as [bs sa]. destruct bs; cbv iota.
  - eexists; eexists; reflexivity.
  - destruct (Z.eqb _ 0); [eexists; eexists; reflexivity|]. destruct (negb _); [eexists; eexists; reflexivity|].
    destruct (Z.leb _ 0); [eexists; eexists; reflexivity | apply trailer_ret].
  - eexists; eexists; reflexivity.
  - destruct (negb _); [eexists; eexists; reflexivity|].
    destruct (Z.leb _ 0); [eexists; eexists; reflexivity | apply trailer_ret].
Qed.

Lemma body_ret : forall f s, exists c t, deflate_body f s = DfRet c t.
Proof.
  intros f s. unfold deflate_body. cbv zeta.
  destruct (_ && _); [eexists; eexists; reflexivity|].
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    first [eexists; eexists; reflexivity | apply run_ret].
Qed.

Lemma deflate_ret : forall f s, exists c t, deflate f s = DfRet c t.
Proof.
  intros f s. unfold deflate. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    first [eexists; eexists; reflexivity | apply body_ret].
Qed.

(** ** 2. One harness call and the harness step, on RT *)

Definition rt_dcall (t : DSt) (din : list Z) (room fl : Z) : Z * DSt * Z * list Z :=
  match deflate fl (next_call_rt t din room) with
  | DfRet c t1 => (c, t1, zlen din - zlen (zs_in (d_strm t1)),
                   skipn (length (zs_out (d_strm t))) (zs_out (d_strm t1)))
  | DfUnmodelled => (Z_STREAM_ERROR, t, 0, [])
  end.

(** RtLoop's [dstep_only], with [rt_dcall] for [d_call] *)
Fixpoint rt_dstep (fuel : nat) (s : DSt) (din : list Z) (fl room stall : Z)
    : rres (dexit * DSt * list Z) :=
  match fuel with
  | O => RNoFuel
  | S fuel' =>
      match rt_dcall s din room fl with
      | (ret, s1, used, made) =>
          rbind (chk ret RZ_OK RZ_BUF_ERROR (if fl =? RZ_FINISH then RZ_STREAM_END else RZ_OK) A19_d_code) (fun _ =>
          let din1 := skipn (Z.to_nat used) din in
          if ret =? RZ_STREAM_END then ROk (DXEnd, s1, made)
          else if negb (fl =? RZ_FINISH) && is_nil din1 && negb (rlen made =? room) then ROk (DXBreak, s1, made)
          else
            let moved := negb (rlen made =? 0) || negb (used =? 0) in
            let stall' := if moved then 0 else stall + 1 in
            if RT_STALL_MAX <? stall' then RAb A20_d_stall
            else rbind (rt_dstep fuel' s1 din1 fl room stall') (fun '(x, s2, more) => ROk (x, s2, made ++ more)))
      end
  end.

(** ** 3. Lexicographic induction over three naturals *)

Definition lex3 (a b : nat * nat * nat) : Prop :=
  let '(c, p, q) := a in let '(c', p', q') := b in
  (c < c')%nat \/ (c = c' /\ (p < p')%nat) \/ (c = c' /\ p = p' /\ (q < q')%nat).

Lemma lex3_ind : forall (Q : nat -> nat -> nat -> Prop),
  (forall c p q, (forall c' p' q', lex3 (c', p', q') (c, p, q) -> Q c' p' q') -> Q c p q) ->
  forall c p q, Q c p q.
Proof.
  intros Q H c. induction c as [c IHc] using (well_founded_induction lt_wf).
  intros p. induction p as [p IHp] using (well_founded_induction lt_wf).
  intros q. induction q as [q IHq] using (well_founded_induction lt_wf).
  apply H. intros c' p' q' [L | [(Ec & L) | (Ec & Ep & L)]].
  - apply IHc. exact L.
  - subst c'. apply IHp. exact L.
  - subst c' p'. apply IHq. exact L.
Qed.

(** the bits pending *)
Definition rkB (s : DSt) : Z := rkT s - 8 * zlen (zs_out (d_strm s)).

Lemma skipn_len_app : forall (k r : list Z), skipn (length k) (k ++ r) = r.
Proof. induction k as [|a k IH]; intros r; cbn [length skipn app]; [reflexivity | apply IH]. Qed.

Lemma chk_ok : forall c fl x, (c = Z_OK \/ c = Z_BUF_ERROR \/ (c = Z_STREAM_END /\ fl = Z_FINISH)) ->
  chk c RZ_OK RZ_BUF_ERROR (if fl =? RZ_FINISH then RZ_STREAM_END else RZ_OK) x = ROk tt.
Proof.
  intros c fl x H. unfold chk.
  destruct H as [-> | [-> | (-> & ->)]]; reflexivity.
Qed.

(** a marker is at most 42 bits, so 6 bytes written pay for it *)
Lemma mbits_le : forall f, 0 <= mbits f <= 42.
Proof. intros f. unfold mbits. repeat match goal with |- context [if ?c then _ else _] => destruct c end; lia. Qed.

(** ** 4. The step ends *)

Section Loop.
Variable Inv : DSt -> Prop.
(** the states a step starts from: only they are handed new input (a later call of the step gets none) *)
Variable Inv0 : DSt -> Prop.
Variable fl R : Z.
Hypothesis HR : 1 <= R.
Hypothesis HRm : mbits fl < 8 * R.
Hypothesis Hfl : 0 <= fl <= 5.

Definition CallFacts (s : DSt) (extra : list Z) (c : Z) (s1 : DSt) : Prop :=
  let t0 := next_call_rt s (zs_in (d_strm s) ++ extra) R in
  rkI t0 /\ GW t0 /\ rkSt t0 /\ (d_status t0 = FINISH_STATE -> fl = Z_FINISH /\ ls_lookahead (d_ls t0) = 0)
  /\ 0 <= ls_lookahead (d_ls t0)
  /\ Inv s1 /\ 0 <= ls_lookahead (d_ls s1) /\ 0 <= bw_valid (ts_bw (d_ts s1))
  /\ (exists k, zs_in (d_strm s) ++ extra = k ++ zs_in (d_strm s1))
  /\ (exists m, zs_out (d_strm s1) = zs_out (d_strm s) ++ m)
  /\ zlen (zs_out (d_strm s1)) + zs_availout (d_strm s1) = zlen (zs_out (d_strm s)) + R
  /\ 0 <= zs_availout (d_strm s1)
  (* the room: filled, or at least 6 bytes written (the stored-corner fix,           ) *)
  /\ (fl <> Z_FINISH -> zs_in (d_strm s1) <> [] ->
      zs_availout (d_strm s1) = 0 \/ zs_availout (d_strm s1) + 6 <= R)
  /\ (fl = Z_FINISH -> c <> Z_STREAM_END ->
      zs_availout (d_strm s1) = 0 \/ zs_availout (d_strm s1) + 6 <= R).

Hypothesis HC : forall s extra c s1, Inv s -> Forall (fun b => 0 <= b < 256) extra ->
  (extra <> [] -> zs_in (d_strm s) = [] /\ Inv0 s) ->
  deflate fl (next_call_rt s (zs_in (d_strm s) ++ extra) R) = DfRet c s1 -> CallFacts s extra c s1.

Definition StepOut (s' : DSt) (x : dexit) : Prop :=
  Inv s' /\ (x = DXBreak -> zs_in (d_strm s') = [] /\ zs_availout (d_strm s') <> 0 /\ fl <> Z_FINISH)
  /\ (x = DXEnd -> fl = Z_FINISH) /\ x <> DXStop.

Lemma rkC_ncr : forall s din ao, rkC (next_call_rt s din ao) = rkC s + 6 * (zlen din - zlen (zs_in (d_strm s))).
Proof. intros s din ao. unfold rkC. cbn [next_call_rt setD_strm d_strm d_ls d_ts setZ_availout setZ_in zs_in]. lia. Qed.

Lemma rkTB_ncr : forall s din ao, rkT (next_call_rt s din ao) = rkT s /\ rkB (next_call_rt s din ao) = rkB s
  /\ rkP (next_call_rt s din ao) = rkP s.
Proof. intros s din ao. split; [reflexivity|]. split; reflexivity. Qed.

Theorem loop_ends : forall c0 p0 q0 s extra stall,
  Inv s -> Forall (fun b => 0 <= b < 256) extra -> (extra <> [] -> zs_in (d_strm s) = [] /\ Inv0 s) ->
  0 <= stall <= RT_STALL_MAX ->
  Z.to_nat (rkC (next_call_rt s (zs_in (d_strm s) ++ extra) R)) = c0 ->
  Z.to_nat (rkP s) = p0 -> Z.to_nat (rkB s) = q0 ->
  exists fuel x s' o, rt_dstep fuel s (zs_in (d_strm s) ++ extra) fl R stall = ROk (x, s', o) /\ StepOut s' x.
Proof using Inv Inv0 fl R HR HRm Hfl HC.
  intros c0 p0 q0. revert c0 p0 q0.
  apply (lex3_ind (fun c0 p0 q0 => forall s extra stall,
    Inv s -> Forall (fun b => 0 <= b < 256) extra -> (extra <> [] -> zs_in (d_strm s) = [] /\ Inv0 s) ->
    0 <= stall <= RT_STALL_MAX ->
    Z.to_nat (rkC (next_call_rt s (zs_in (d_strm s) ++ extra) R)) = c0 ->
    Z.to_nat (rkP s) = p0 -> Z.to_nat (rkB s) = q0 ->
    exists fuel x s' o, rt_dstep fuel s (zs_in (d_strm s) ++ extra) fl R stall = ROk (x, s', o) /\ StepOut s' x)).
  intros c0 p0 q0 IH s extra stall Is Hex Hnew Hst Ec Ep Eq.
  set (din := zs_in (d_strm s) ++ extra) in *.
  set (t0 := next_call_rt s din R) in *.
  destruct (deflate_ret fl t0) as (c & s1 & Ed).
  destruct (HC s extra c s1 Is Hex Hnew Ed)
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
  assert (Hone : forall n, rt_dstep (S n) s din fl R stall =
    (if c =? RZ_STREAM_END then ROk (DXEnd, s1, m)
     else if negb (fl =? RZ_FINISH) && is_nil (zs_in (d_strm s1)) && negb (rlen m =? R) then ROk (DXBreak, s1, m)
     else
       let moved := negb (rlen m =? 0) || negb (zlen din - zlen (zs_in (d_strm s1)) =? 0) in
       let stall' := if moved then 0 else stall + 1 in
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
  (* no exit: the room was filled, or at least 6 bytes were written *)
  assert (A0 : zs_availout (d_strm s1) = 0 \/ zs_availout (d_strm s1) + 6 <= R).
  { destruct (Z.eqb_spec fl Z_FINISH) as [EF|EF]; [exact (Fin EF EC)|].
    destruct (zs_in (d_strm s1)) as [|x r] eqn:Ein; [|exact (Fill EF ltac:(discriminate))].
    left. apply andb_false_iff in Bk. destruct Bk as [Bk|Bk].
    - apply andb_false_iff in Bk. destruct Bk as [Bk|Bk]; [|discriminate Bk].
      apply negb_false_iff, Z.eqb_eq in Bk. exfalso. exact (EF Bk).
    - apply negb_false_iff, Z.eqb_eq in Bk. lia. }
  (* the bytes written pay for the marker *)
  assert (Hm1 : 1 <= rlen m /\ mbits fl < 8 * rlen m)
    by (pose proof (mbits_le fl); destruct A0 as [A0|A0]; split; lia).
  destruct Hm1 as (Hm1 & Hm8).
  (* the rank falls *)
  assert (Ct0 : rkC t0 = rkC s + 6 * (zlen din - zlen (zs_in (d_strm s)))) by (unfold t0; apply rkC_ncr).
  destruct (rkTB_ncr s din R) as (Tt0 & Bt0 & Pt0). fold t0 in Tt0, Bt0, Pt0.
  assert (Cnn : forall u, rkI u -> 0 <= ls_lookahead (d_ls u) -> 0 <= rkC u).
  { intros u (U1 & U2 & U3) U4. unfold rkC. pose proof (zlen_nn (zs_in (d_strm u))). lia. }
  assert (Bnn : forall u, 0 <= bw_valid (ts_bw (d_ts u)) -> 0 <= rkB u).
  { intros u U. unfold rkB, rkT, bwT. pose proof (zlen_nn (bw_out (ts_bw (d_ts u)))). lia. }
  pose proof (Cnn t0 I0 La0) as C0nn. pose proof (Cnn s1 I1 La1) as C1nn.
  assert (B0nn : 0 <= rkB s).
  { apply Bnn. destruct G0 as (V & _). unfold SV in V. unfold t0, din in V.
    cbn [next_call_rt setD_strm d_ts] in V. lia. }
  pose proof (Bnn s1 V1) as B1nn.
  assert (Pnn : forall u, 0 <= rkP u)
    by (intros u; unfold rkP; repeat match goal with |- context [if ?c then _ else _] => destruct c end; lia).
  assert (Bdrop : rkC s1 = rkC t0 -> rkP s1 = rkP t0 -> rkB s1 < rkB s).
  { intros Ce Pe. pose proof (T1 Ce Pe) as T. unfold rkB in *. rewrite Hm in *.
    unfold zlen in *. rewrite length_app in *. unfold rlen in Hm8. lia. }
  (* the next call *)
  assert (Hlex : lex3 (Z.to_nat (rkC (next_call_rt s1 (zs_in (d_strm s1) ++ []) R)), Z.to_nat (rkP s1),
                       Z.to_nat (rkB s1)) (c0, p0, q0)).
  { rewrite rkC_ncr, app_nil_r. rewrite <- Ec, <- Ep, <- Eq. rewrite <- Pt0.
    assert (E6 : rkC s1 + 6 * (zlen (zs_in (d_strm s1)) - zlen (zs_in (d_strm s1))) = rkC s1) by lia.
    rewrite E6. cbn [lex3].
    destruct (Z.lt_ge_cases (rkC s1) (rkC t0)) as [L|L]; [left; apply Z2Nat.inj_lt; lia|].
    assert (Ce : rkC s1 = rkC t0) by lia. right.
    destruct (Z.lt_ge_cases (rkP s1) (rkP t0)) as [L2|L2];
      [left; split; [rewrite Ce; reflexivity | apply Z2Nat.inj_lt; [apply Pnn | apply Pnn | lia]]|].
    assert (Pe : rkP s1 = rkP t0) by lia. right. split; [rewrite Ce; reflexivity|]. split; [rewrite Pe; reflexivity|].
    apply Z2Nat.inj_lt; [lia | lia | exact (Bdrop Ce Pe)]. }
  destruct (IH _ _ _ Hlex s1 [] 0 Is1 (Forall_nil _) ltac:(intros N; exfalso; exact (N eq_refl))
              ltac:(unfold RT_STALL_MAX; lia) eq_refl eq_refl eq_refl) as (n & x & s' & o & Er & Out).
  rewrite app_nil_r in Er.
  exists (S n), x, s', (m ++ o). rewrite Hone, EC'. rewrite ?Bk. cbv iota zeta.
  replace (negb (rlen m =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; lia).
  cbn [orb]. change (RT_STALL_MAX <? 0) with false. cbv iota.
  rewrite Er. cbn [rbind]. split; [reflexivity | exact Out].
Qed.

End Loop.
