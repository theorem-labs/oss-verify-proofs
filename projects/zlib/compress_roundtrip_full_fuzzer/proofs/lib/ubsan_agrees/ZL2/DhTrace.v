(** * ZL2.DhTrace —        DH (the deflate half's composition): what one harness step at RT's deflate does to the
      session's data, the bytes fed and the bytes written.

    OWNER: mmap-port (          ;           /         DH's 1.3.1 composition after D3). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    g-residue's D4d gives, at each class, that a harness step [rt_dstep] ends, with the class's state invariant [J]
    (D4dHC's [InvC]) at its end.  [J] holds the session invariant with the bytes fed existentially.  DH needs the step's
    own bytes: the end state's invariant at [fed ++ p] (the harness's piece), and its output as the bytes before plus
    the bytes the step returned.  This file follows one run of [rt_dstep] call by call:
    - [trace]: from [InvC], the class's session invariant [inv] at [fed] (any predicate the class's keep carries over
      one RT call, J2's [sess_keep] shape), and the step's input [zs_in ++ extra]: the end state has [inv] at
      [fed ++ extra], its output is the start's output then the step's bytes, and at Z_STREAM_END it is [ended];
    - [trace_init]: the same from deflateInit2's state ([InvI], D4dInit), whose first call D4dInit's [hc_init] covers;
    - [trace_mark]: at a partial / sync / full flush, given the class's three one-call facts at its open state [MI]
      (D4c's marker_call_open / _full / _break shape), a step that breaks ends on [FP], the flush point. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.CresChain plain_halts.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop ubsan_agrees.ZL2.D4dLoop ubsan_agrees.ZL2.D4dHC ubsan_agrees.ZL2.D4dInitLoop ubsan_agrees.ZL2.D4dInit.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. One call of the step, unfolded *)

(** the step's first call, with its three exits *)
Lemma dh_one : forall n s din fl R stall c s1,
  deflate fl (next_call_rt s din R) = DfRet c s1 ->
  chk c RZ_OK RZ_BUF_ERROR (if fl =? RZ_FINISH then RZ_STREAM_END else RZ_OK) A19_d_code = ROk tt ->
  rt_dstep (S n) s din fl R stall =
    (let din1 := skipn (Z.to_nat (zlen din - zlen (zs_in (d_strm s1)))) din in
     let made := skipn (length (zs_out (d_strm s))) (zs_out (d_strm s1)) in
     if c =? RZ_STREAM_END then ROk (DXEnd, s1, made)
     else if negb (fl =? RZ_FINISH) && is_nil din1 && negb (rlen made =? R) then ROk (DXBreak, s1, made)
     else
       let moved := negb (rlen made =? 0) || negb (zlen din - zlen (zs_in (d_strm s1)) =? 0) in
       let stall' := if moved then 0 else stall + 1 in
       if RT_STALL_MAX <? stall' then RAb A20_d_stall
       else rbind (rt_dstep n s1 din1 fl R stall') (fun '(x, s2, more) => ROk (x, s2, made ++ more))).
Proof.
  intros n s din fl R stall c s1 Ed Hc. cbn [rt_dstep]. unfold rt_dcall. rewrite Ed. cbv iota beta.
  rewrite Hc. cbn [rbind]. reflexivity.
Qed.

Lemma dh_rbind_ok : forall {A B : Type} (m : rres A) (f : A -> rres B) (b : B),
  rbind m f = ROk b -> exists a, m = ROk a /\ f a = ROk b.
Proof. intros A B m f b H. destruct m as [a| |]; cbn [rbind] in H; [exists a; split; [reflexivity | exact H]| |];
  discriminate H. Qed.

(** ** 2. The trace, from the class's state invariant *)

Section Trace.
Variable J : DSt -> Prop.
Variable fl R : Z.
Hypothesis HR : 1 <= R.
Hypothesis Hfl : 0 <= fl <= 5.
Hypothesis JK : forall s extra c s1, J s -> Forall (fun b => 0 <= b < 256) extra ->
  deflate fl (next_call_rt s (zs_in (d_strm s) ++ extra) R) = DfRet c s1 -> J s1.
Hypothesis JV : forall s, J s -> ~ (d_status s = FINISH_STATE /\ zs_in (d_strm s) <> []) ->
  0 <= bw_valid (ts_bw (d_ts s)) <= 16.

(** the class's session invariant at the bytes fed, and its end state *)
Variable inv : DSt -> list Z -> Prop.
Variable ended : DSt -> list Z -> Prop.
Hypothesis Hkeep : forall t fed extra c t1, inv t fed -> Forall (fun b => 0 <= b < 256) extra ->
  deflate fl (next_call_rt t (zs_in (d_strm t) ++ extra) R) = DfRet c t1 ->
  inv t1 (fed ++ extra) /\ (c = Z_STREAM_END -> ended t1 (fed ++ extra)).

Definition TraceOut (s s' : DSt) (fed : list Z) (x : dexit) (o : list Z) : Prop :=
  inv s' fed /\ zs_out (d_strm s') = zs_out (d_strm s) ++ o /\ (x = DXEnd -> ended s' fed).

(** the rest of a step after one call that leaves [s1]: the shared induction step *)
Lemma trace_step : forall n s extra c s1 stall x s' o fed,
  (forall s1' stall' x' s'' o' fed', rt_dstep n s1' (zs_in (d_strm s1')) fl R stall' = ROk (x', s'', o') ->
     InvC J fl s1' -> inv s1' fed' -> TraceOut s1' s'' fed' x' o') ->
  CallFacts (InvC J fl) fl R s extra c s1 ->
  inv s1 (fed ++ extra) -> (c = Z_STREAM_END -> ended s1 (fed ++ extra)) ->
  deflate fl (next_call_rt s (zs_in (d_strm s) ++ extra) R) = DfRet c s1 ->
  rt_dstep (S n) s (zs_in (d_strm s) ++ extra) fl R stall = ROk (x, s', o) ->
  TraceOut s s' (fed ++ extra) x o.
Proof.
  intros n s extra c s1 stall x s' o fed IH CF Hi1 He1 Ed H.
  destruct CF as (I0 & G0 & St0 & F0 & La0 & Is1 & La1 & V1 & (k & Hk) & (m & Hm) & Ro & Ao & Fill & Fin).
  set (din := zs_in (d_strm s) ++ extra) in *.
  assert (Hused : zlen din - zlen (zs_in (d_strm s1)) = zlen k)
    by (rewrite Hk; unfold zlen; rewrite length_app; lia).
  assert (Hdin1 : skipn (Z.to_nat (zlen din - zlen (zs_in (d_strm s1)))) din = zs_in (d_strm s1)).
  { rewrite Hused, Hk. unfold zlen. rewrite Nat2Z.id. apply skipn_len_app. }
  assert (Hmade : skipn (length (zs_out (d_strm s))) (zs_out (d_strm s1)) = m)
    by (rewrite Hm; apply skipn_len_app).
  destruct (chk c RZ_OK RZ_BUF_ERROR (if fl =? RZ_FINISH then RZ_STREAM_END else RZ_OK) A19_d_code)
    as [[]| |] eqn:Ec.
  2-3: exfalso; cbn [rt_dstep] in H; unfold rt_dcall in H; fold din in H; rewrite Ed in H; cbv iota beta in H;
       rewrite Ec in H; cbn [rbind] in H; discriminate H.
  rewrite (dh_one n s din fl R stall c s1 Ed Ec) in H. cbv zeta in H. rewrite Hdin1, Hmade in H.
  revert H. destruct (c =? RZ_STREAM_END) eqn:EC; intros H.
  { apply Z.eqb_eq in EC. injection H as <- <- <-.
    split; [exact Hi1|]. split; [exact Hm|]. intros _. apply He1. rewrite EC. reflexivity. }
  revert H. destruct (negb (fl =? RZ_FINISH) && is_nil (zs_in (d_strm s1)) && negb (rlen m =? R)); intros H.
  { injection H as <- <- <-.
    split; [exact Hi1|]. split; [exact Hm|]. intros D; discriminate D. }
  revert H. match goal with |- (if ?b then RAb _ else _) = _ -> _ => destruct b end; intros H; [discriminate H|].
  destruct (dh_rbind_ok _ _ _ H) as ([[x2 s2] more] & Er & Ef).
  cbn beta iota in Ef. injection Ef as <- <- <-.
  destruct (IH s1 _ x2 s2 more (fed ++ extra) Er Is1 Hi1) as (Hi2 & Ho2 & He2).
  split; [exact Hi2|]. split; [rewrite Ho2, Hm, app_assoc; reflexivity | exact He2].
Qed.

Theorem trace : forall fuel s extra stall x s' o fed,
  rt_dstep fuel s (zs_in (d_strm s) ++ extra) fl R stall = ROk (x, s', o) ->
  InvC J fl s -> inv s fed -> Forall (fun b => 0 <= b < 256) extra ->
  (extra <> [] -> zs_in (d_strm s) = [] /\ Inv0C J fl s) ->
  TraceOut s s' (fed ++ extra) x o.
Proof using J fl R HR Hfl JK JV inv ended Hkeep.
  induction fuel as [|n IH]; intros s extra stall x s' o fed H Is Hi Hex Hnew; [discriminate H|].
  destruct (deflate_ret fl (next_call_rt s (zs_in (d_strm s) ++ extra) R)) as (c & s1 & Ed).
  pose proof (hc_cls J fl R HR Hfl JK JV s extra c s1 Is Hex Hnew Ed) as CF.
  destruct (Hkeep s fed extra c s1 Hi Hex Ed) as (Hi1 & He1).
  refine (trace_step n s extra c s1 stall x s' o fed _ CF Hi1 He1 Ed H).
  intros s1' stall' x' s'' o' fed' Er Is1 Hi1'.
  rewrite <- (app_nil_r fed').
  apply (IH s1' [] stall' x' s'' o' fed'); [rewrite app_nil_r; exact Er | exact Is1 | exact Hi1' | constructor |].
  intros N; exfalso; exact (N eq_refl).
Qed.

(** from deflateInit2's state: the first call is D4dInit's *)
Theorem trace_init : forall fuel s extra stall x s' o fed,
  rt_dstep fuel s (zs_in (d_strm s) ++ extra) fl R stall = ROk (x, s', o) ->
  InvI J s -> inv s fed -> Forall (fun b => 0 <= b < 256) extra -> zs_in (d_strm s) = [] ->
  (extra <> [] \/ fl = Z_FINISH) ->
  TraceOut s s' (fed ++ extra) x o.
Proof using J fl R HR Hfl JK JV inv ended Hkeep.
  intros [|n] s extra stall x s' o fed H Is Hi Hex Hin Hpc; [discriminate H|].
  destruct (deflate_ret fl (next_call_rt s (zs_in (d_strm s) ++ extra) R)) as (c & s1 & Ed).
  pose proof (hc_init J fl R HR Hfl JK JV s extra c s1 Is Hex Hin Hpc Ed) as CF.
  destruct (Hkeep s fed extra c s1 Hi Hex Ed) as (Hi1 & He1).
  refine (trace_step n s extra c s1 stall x s' o fed _ CF Hi1 He1 Ed H).
  intros s1' stall' x' s'' o' fed' Er Is1 Hi1'.
  rewrite <- (app_nil_r fed').
  apply (trace n s1' [] stall' x' s'' o' fed'); [rewrite app_nil_r; exact Er | exact Is1 | exact Hi1' | constructor |].
  intros N; exfalso; exact (N eq_refl).
Qed.

End Trace.

(** ** 3. A marker step breaks on the flush point *)

Section Mark.
Variable J : DSt -> Prop.
Variable fl R : Z.
Hypothesis HR : 1 <= R.
Hypothesis Hfl : 0 <= fl <= 5.
Hypothesis JK : forall s extra c s1, J s -> Forall (fun b => 0 <= b < 256) extra ->
  deflate fl (next_call_rt s (zs_in (d_strm s) ++ extra) R) = DfRet c s1 -> J s1.
Hypothesis JV : forall s, J s -> ~ (d_status s = FINISH_STATE /\ zs_in (d_strm s) <> []) ->
  0 <= bw_valid (ts_bw (d_ts s)) <= 16.

(** the step's one call, as its three exits: the stream ends, the step breaks, or the step goes on *)
Lemma step_cases : forall n s extra c s1 stall x s' o,
  CallFacts (InvC J fl) fl R s extra c s1 ->
  deflate fl (next_call_rt s (zs_in (d_strm s) ++ extra) R) = DfRet c s1 ->
  rt_dstep (S n) s (zs_in (d_strm s) ++ extra) fl R stall = ROk (x, s', o) ->
  exists m, zs_out (d_strm s1) = zs_out (d_strm s) ++ m /\ zs_availout (d_strm s1) = R - rlen m
  /\ ( (c = Z_STREAM_END /\ x = DXEnd /\ s' = s1 /\ o = m)
     \/ (c <> Z_STREAM_END /\ x = DXBreak /\ s' = s1 /\ o = m /\ fl <> Z_FINISH /\ zs_in (d_strm s1) = []
         /\ zs_availout (d_strm s1) <> 0)
     \/ (c <> Z_STREAM_END /\ (fl = Z_FINISH \/ zs_in (d_strm s1) <> [] \/ zs_availout (d_strm s1) = 0)
         /\ exists stall' more, rt_dstep n s1 (zs_in (d_strm s1)) fl R stall' = ROk (x, s', more) /\ o = m ++ more) ).
Proof.
  intros n s extra c s1 stall x s' o CF Ed H.
  destruct CF as (I0 & G0 & St0 & F0 & La0 & Is1 & La1 & V1 & (k & Hk) & (m & Hm) & Ro & Ao & Fill & Fin).
  set (din := zs_in (d_strm s) ++ extra) in *.
  assert (Hused : zlen din - zlen (zs_in (d_strm s1)) = zlen k)
    by (rewrite Hk; unfold zlen; rewrite length_app; lia).
  assert (Hdin1 : skipn (Z.to_nat (zlen din - zlen (zs_in (d_strm s1)))) din = zs_in (d_strm s1)).
  { rewrite Hused, Hk. unfold zlen. rewrite Nat2Z.id. apply skipn_len_app. }
  assert (Hmade : skipn (length (zs_out (d_strm s))) (zs_out (d_strm s1)) = m)
    by (rewrite Hm; apply skipn_len_app).
  assert (Hav : zs_availout (d_strm s1) = R - rlen m)
    by (unfold rlen; unfold zlen in Ro; rewrite Hm, length_app in Ro; lia).
  exists m. split; [exact Hm|]. split; [exact Hav|].
  destruct (chk c RZ_OK RZ_BUF_ERROR (if fl =? RZ_FINISH then RZ_STREAM_END else RZ_OK) A19_d_code)
    as [[]| |] eqn:Ec.
  2-3: exfalso; cbn [rt_dstep] in H; unfold rt_dcall in H; fold din in H; rewrite Ed in H; cbv iota beta in H;
       rewrite Ec in H; cbn [rbind] in H; discriminate H.
  rewrite (dh_one n s din fl R stall c s1 Ed Ec) in H. cbv zeta in H. rewrite Hdin1, Hmade in H.
  revert H. destruct (c =? RZ_STREAM_END) eqn:EC; intros H.
  { apply Z.eqb_eq in EC. injection H as <- <- <-. left. split; [exact EC|]. split; [reflexivity|]. split; reflexivity. }
  apply Z.eqb_neq in EC. right.
  revert H. destruct (negb (fl =? RZ_FINISH) && is_nil (zs_in (d_strm s1)) && negb (rlen m =? R)) eqn:Bk; intros H.
  { injection H as <- <- <-. left.
    apply andb_prop in Bk. destruct Bk as (Bk & B3). apply andb_prop in Bk. destruct Bk as (B1 & B2).
    apply negb_true_iff, Z.eqb_neq in B1, B3.
    split; [exact EC|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact B1|].
    split; [destruct (zs_in (d_strm s1)); [reflexivity | discriminate B2]|]. lia. }
  right. split; [exact EC|].
  split.
  { apply andb_false_iff in Bk. destruct Bk as [Bk|Bk].
    - apply andb_false_iff in Bk. destruct Bk as [Bk|Bk].
      + left. apply negb_false_iff, Z.eqb_eq in Bk. exact Bk.
      + right; left. destruct (zs_in (d_strm s1)); [discriminate Bk | intros D; discriminate D].
    - right; right. apply negb_false_iff, Z.eqb_eq in Bk. lia. }
  revert H. match goal with |- (if ?b then RAb _ else _) = _ -> _ => destruct b end; intros H; [discriminate H|].
  destruct (dh_rbind_ok _ _ _ H) as ([[x2 s2] more] & Er & Ef).
  cbn beta iota in Ef. injection Ef as <- <- <-.
  exists (if negb (rlen m =? 0) || negb (zlen din - zlen (zs_in (d_strm s1)) =? 0) then 0 else stall + 1), more.
  split; [exact Er | reflexivity].
Qed.

(** the class's open state and its flush point, with D4c's three one-call facts at a marker *)
Variable MI : DSt -> list Z -> Prop.
Variable FP : DSt -> list Z -> Prop.
Hypothesis Hnf : fl <> Z_FINISH.
Hypothesis Hrk : RANK (-1) < RANK fl.
Hypothesis HmOpen : forall t fed extra c t1, MI t fed -> Forall (fun b => 0 <= b < 256) extra ->
  deflate fl (next_call_rt t (zs_in (d_strm t) ++ extra) R) = DfRet c t1 -> MI t1 (fed ++ extra).
Hypothesis HmFull : forall t fed extra c t1, MI t fed -> Forall (fun b => 0 <= b < 256) extra ->
  deflate fl (next_call_rt t (zs_in (d_strm t) ++ extra) R) = DfRet c t1 -> zs_availout (d_strm t1) = 0 ->
  d_lastflush t1 = -1.
Hypothesis HmBreak : forall t fed extra c t1, MI t fed -> Forall (fun b => 0 <= b < 256) extra ->
  (zs_in (d_strm t) ++ extra <> [] \/ RANK (d_lastflush t) < RANK fl) ->
  deflate fl (next_call_rt t (zs_in (d_strm t) ++ extra) R) = DfRet c t1 -> zs_availout (d_strm t1) <> 0 ->
  FP t1 (fed ++ extra).

(** after a first call that keeps [MI] (from [InvC], or from deflateInit2's state), the rest of a breaking step *)
Lemma mark_rest : forall n s extra c s1 stall s' o fed,
  (forall s1' stall' s'' o' fed', rt_dstep n s1' (zs_in (d_strm s1')) fl R stall' = ROk (DXBreak, s'', o') ->
     InvC J fl s1' -> MI s1' fed' -> (zs_in (d_strm s1') <> [] \/ RANK (d_lastflush s1') < RANK fl) -> FP s'' fed') ->
  CallFacts (InvC J fl) fl R s extra c s1 ->
  deflate fl (next_call_rt s (zs_in (d_strm s) ++ extra) R) = DfRet c s1 ->
  MI s1 (fed ++ extra) -> (zs_availout (d_strm s1) = 0 -> d_lastflush s1 = -1) ->
  (zs_availout (d_strm s1) <> 0 -> FP s1 (fed ++ extra)) ->
  rt_dstep (S n) s (zs_in (d_strm s) ++ extra) fl R stall = ROk (DXBreak, s', o) ->
  FP s' (fed ++ extra).
Proof using J fl R MI FP Hnf Hrk.
  intros n s extra c s1 stall s' o fed IH CF Ed Hm1 Hfu Hbr H.
  pose proof CF as (_ & _ & _ & _ & _ & Is1 & _).
  destruct (step_cases n s extra c s1 stall DXBreak s' o CF Ed H)
    as (m & Hm & Hav & [(_ & D & _) | [(_ & _ & -> & _ & _ & _ & A) | (_ & Hc & st' & more & Er & _)]]).
  - discriminate D.
  - exact (Hbr A).
  - apply (IH s1 st' s' more (fed ++ extra) Er Is1 Hm1).
    destruct Hc as [F | [I | A]]; [exfalso; exact (Hnf F) | left; exact I | right; rewrite (Hfu A); exact Hrk].
Qed.

Theorem trace_mark : forall fuel s extra stall s' o fed,
  rt_dstep fuel s (zs_in (d_strm s) ++ extra) fl R stall = ROk (DXBreak, s', o) ->
  InvC J fl s -> MI s fed -> Forall (fun b => 0 <= b < 256) extra ->
  (extra <> [] -> zs_in (d_strm s) = [] /\ Inv0C J fl s) ->
  (zs_in (d_strm s) ++ extra <> [] \/ RANK (d_lastflush s) < RANK fl) ->
  FP s' (fed ++ extra).
Proof using J fl R HR Hfl JK JV MI FP Hnf Hrk HmOpen HmFull HmBreak.
  induction fuel as [|n IH]; intros s extra stall s' o fed H Is Hm Hex Hnew Hnd; [discriminate H|].
  destruct (deflate_ret fl (next_call_rt s (zs_in (d_strm s) ++ extra) R)) as (c & s1 & Ed).
  pose proof (hc_cls J fl R HR Hfl JK JV s extra c s1 Is Hex Hnew Ed) as CF.
  refine (mark_rest n s extra c s1 stall s' o fed _ CF Ed (HmOpen s fed extra c s1 Hm Hex Ed)
            (HmFull s fed extra c s1 Hm Hex Ed) (HmBreak s fed extra c s1 Hm Hex Hnd Ed) H).
  intros s1' stall' s'' o' fed' Er Is1 Hm1 Hnd1.
  rewrite <- (app_nil_r fed').
  apply (IH s1' [] stall' s'' o' fed'); [rewrite app_nil_r; exact Er | exact Is1 | exact Hm1 | constructor | |].
  - intros N; exfalso; exact (N eq_refl).
  - rewrite app_nil_r. exact Hnd1.
Qed.

End Mark.
