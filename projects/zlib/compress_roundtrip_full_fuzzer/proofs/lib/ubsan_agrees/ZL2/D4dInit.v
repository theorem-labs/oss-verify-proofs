(** * ZL2.D4dInit —        D4d: the stream's first harness step, from deflateInit2's state (INIT_STATE at zlib and
      raw, GZIP_STATE at gzip; nothing pending), ends as D4dHC's steps do.

    OWNER: g-residue (          ; mmap-port        ask). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    - [init_status]: a call from INIT / GZIP with nothing pending, room, and input given or Z_FINISH ends BUSY or
      FINISH (raw INIT goes to BUSY at once; the zlib / gzip header sets BUSY; deflate_run keeps BUSY or FINISH,
      D4dKeep.run_keep).  The only exit that would keep INIT is the BUF_ERROR test (no input and a flush ranked no
      higher than the last), which the piece condition rules out: the init states record no last_flush.
    - Section [ClsI], over D4dHC's class hypotheses: [LKsI] is D4dHC's [LKs] with "INIT or GZIP, nothing pending" in
      place of "BUSY or FINISH"; [hc_init] gives D4dLoop's CallFacts with [InvC] after the first call; [init_step_ends]
      is D4dInitLoop's [init_ends] at the class: the first step from [J /\ LKsI] ends, with D4dHC's StepOut. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.CresChain plain_halts.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.SwWin plain_halts.SwFill plain_halts.SwEv plain_halts.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.D4dRank plain_halts.ZL2.D4dTrip plain_halts.ZL2.D4dStored ubsan_agrees.ZL2.D4dCall ubsan_agrees.ZL2.D4dCall2 plain_halts.ZL2.D4dRoom
  ubsan_agrees.ZL2.D4dRoom2 ubsan_agrees.ZL2.D4dRoom3 ubsan_agrees.ZL2.D4dLoop plain_halts.ZL2.D4dDrain ubsan_agrees.ZL2.D4dDrain2 ubsan_agrees.ZL2.D4dDrain3 ubsan_agrees.ZL2.D4dKeep ubsan_agrees.ZL2.D4dHC ubsan_agrees.ZL2.D4dInitLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2 Require D4dTot3.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The first call leaves INIT / GZIP *)

Lemma init_status : forall f t0 c t1, 0 <= f <= 5 -> DR t0 -> bw_out (ts_bw (d_ts t0)) = [] ->
  (d_status t0 = INIT_STATE \/ d_status t0 = GZIP_STATE) -> 0 < zs_availout (d_strm t0) ->
  (zs_in (d_strm t0) <> [] \/ f = Z_FINISH) ->
  deflate f t0 = DfRet c t1 -> d_status t1 = BUSY_STATE \/ d_status t1 = FINISH_STATE.
Proof.
  intros f t0 c t1 Hf D0 Q0 S0 A0 P0 E.
  unfold deflate in E. cbv zeta in E.
  replace ((Z.ltb Z_BLOCK f) || (Z.ltb f 0)) with false in E
    by (symmetry; apply orb_false_iff; split; apply Z.ltb_ge; unfold Z_BLOCK; lia).
  cbv iota in E.
  replace ((Z.eqb (d_status t0) FINISH_STATE) && negb (Z.eqb f Z_FINISH)) with false in E
    by (destruct S0 as [S|S]; rewrite S; reflexivity).
  cbv iota in E.
  replace (Z.eqb (zs_availout (d_strm t0)) 0) with false in E by (symmetry; apply Z.eqb_neq; lia).
  cbv iota in E.
  set (s0 := setD_lastflush f t0) in E.
  assert (Q00 : bw_out (ts_bw (d_ts s0)) = []) by exact Q0.
  rewrite Q00 in E. cbv iota in E. change (negb (zlen [] =? 0)) with false in E. cbv iota in E.
  assert (Nb : (Z.eqb (zlen (zs_in (d_strm s0))) 0) && (Z.leb (RANK f) (RANK (d_lastflush t0)))
               && negb (Z.eqb f Z_FINISH) = false).
  { destruct P0 as [N|Ff].
    - replace (Z.eqb (zlen (zs_in (d_strm s0))) 0) with false; [reflexivity|].
      symmetry. apply Z.eqb_neq. change (zs_in (d_strm s0)) with (zs_in (d_strm t0)).
      destruct (zs_in (d_strm t0)) as [|b r]; [exfalso; exact (N eq_refl)|]. unfold zlen. cbn [length]. lia.
    - rewrite Ff. change (negb (Z_FINISH =? Z_FINISH)) with false. rewrite andb_false_r. reflexivity. }
  rewrite Nb in E. cbv iota in E.
  (* deflate_body from s0: INIT / GZIP *)
  assert (Ds0 : DR s0) by exact D0.
  assert (Ss0 : d_status s0 = INIT_STATE \/ d_status s0 = GZIP_STATE) by exact S0.
  unfold deflate_body in E. cbv zeta in E.
  replace ((Z.eqb (d_status s0) FINISH_STATE) && negb (Z.eqb (zlen (zs_in (d_strm s0))) 0)) with false in E
    by (destruct Ss0 as [S|S]; rewrite S; reflexivity).
  cbv iota in E.
  (* from a BUSY state with nothing pending, deflate_run ends BUSY or FINISH *)
  assert (RB : forall x, DR x -> bw_out (ts_bw (d_ts x)) = [] -> d_status x = BUSY_STATE ->
             deflate_run f x = DfRet c t1 -> d_status t1 = BUSY_STATE \/ d_status t1 = FINISH_STATE).
  { intros x Dx Qx Sx Ex.
    assert (Stx : rkSt x) by (unfold rkSt; right; right; left; exact Sx).
    assert (Fx : FC f x) by (intros H; rewrite Sx in H; discriminate H).
    destruct (run_keep f x c t1 Dx Qx Stx Fx Ex) as (_ & _ & _ & _ & _ & _ & Bu).
    exact (Bu (or_introl Sx)). }
  (* the header path: zlib or gzip header, the drain, then deflate_run *)
  assert (Hh : forall h, (h = zlib_header \/ h = gzip_header) ->
            (if negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending (h s0)))))) 0)
             then DfRet Z_OK (setD_lastflush (-1) (flush_pending (h s0)))
             else deflate_run f (flush_pending (h s0))) = DfRet c t1 ->
            d_status t1 = BUSY_STATE \/ d_status t1 = FINISH_STATE).
  { intros h Hh E2.
    assert (HP : d_cfg (h s0) = d_cfg s0 /\ d_ls (h s0) = d_ls s0 /\ ts_symnext (d_ts (h s0)) = ts_symnext (d_ts s0)
                 /\ bw_valid (ts_bw (d_ts (h s0))) = bw_valid (ts_bw (d_ts s0))
                 /\ zs_availout (d_strm (h s0)) = zs_availout (d_strm s0) /\ d_status (h s0) = BUSY_STATE).
    { destruct (header_in s0) as (I1 & S1 & I2 & S2).
      destruct Hh as [-> | ->]; [destruct (zlib_header_q s0) as (A & B & C & D & G) | destruct (gzip_header_q s0) as (A & B & C & D & G)];
        repeat split; assumption. }
    destruct HP as (C1 & L1 & S1 & V1 & A1 & B1).
    pose proof Ds0 as (_ & _ & _ & V0 & Av0 & _).
    destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending (h s0)))))) 0)) eqn:Ep.
    - injection E2 as <- <-. left. cbn [d_status setD_lastflush]. rewrite fp_status2. exact B1.
    - apply negb_false_iff, Z.eqb_eq in Ep.
      destruct (fp_parts (h s0)) as (FL & FI & FS & _).
      assert (Df : DR (flush_pending (h s0))).
      { apply (dr_frame s0); [exact Ds0 | rewrite fp_cfg; exact C1 | rewrite FL; exact L1 | rewrite FS; exact S1 | |].
        + left. apply fp_v7. lia.
        + pose proof (fp_av (h s0) ltac:(lia)). lia. }
      apply (RB _ Df (zlen_nil' _ Ep)); [rewrite fp_status2; exact B1 | exact E2]. }
  destruct ((Z.eqb (d_status s0) INIT_STATE) && (Z.eqb (d_wrap s0) 0)) eqn:Er.
  - (* raw: BUSY at once *)
    cbn [d_status setD_status] in E. change (Z.eqb BUSY_STATE INIT_STATE) with false in E.
    change (Z.eqb BUSY_STATE GZIP_STATE) with false in E. cbv iota in E.
    apply (RB (setD_status BUSY_STATE s0)); [exact Ds0 | exact Q00 | reflexivity | exact E].
  - cbv iota in E.
    destruct (Z.eqb (d_status s0) INIT_STATE) eqn:EI; [exact (Hh zlib_header (or_introl eq_refl) E)|].
    destruct (Z.eqb (d_status s0) GZIP_STATE) eqn:EG; [exact (Hh gzip_header (or_intror eq_refl) E)|].
    exfalso. destruct Ss0 as [S|S]; rewrite S in EI, EG; discriminate.
Qed.

(** ** 2. The first call's facts at a class *)

Section ClsI.
Variable J : DSt -> Prop.
Variable fl R : Z.
Hypothesis HR : 1 <= R.
Hypothesis Hfl : 0 <= fl <= 5.
Hypothesis JK : forall s extra c s1, J s -> Forall (fun b => 0 <= b < 256) extra ->
  deflate fl (next_call_rt s (zs_in (d_strm s) ++ extra) R) = DfRet c s1 -> J s1.
Hypothesis JV : forall s, J s -> ~ (d_status s = FINISH_STATE /\ zs_in (d_strm s) <> []) ->
  0 <= bw_valid (ts_bw (d_ts s)) <= 16.

(** D4dHC's LKs at deflateInit2's state: INIT or GZIP with nothing pending, for BUSY or FINISH *)
Definition LKsI (s : DSt) : Prop :=
  rkI s /\ LW s /\ GS (d_cfg s)
  /\ (dg_level (d_cfg s) <> 0 -> MLc (d_cfg s) (ls_matchlen (d_ls s)) (ls_lookahead (d_ls s)))
  /\ (dg_level (d_cfg s) = 0 ->
      0 <= bw_valid (ts_bw (d_ts s)) <= 16 /\ 0 <= ls_blockstart (d_ls s) /\ ls_lookahead (d_ls s) = 0)
  /\ (d_status s = INIT_STATE \/ d_status s = GZIP_STATE) /\ bw_out (ts_bw (d_ts s)) = []
  /\ zs_totalout (d_strm s) = zlen (zs_out (d_strm s)) /\ zs_totalin (d_strm s) = zlen (zs_done (d_strm s)).

Definition InvI (s : DSt) : Prop := J s /\ LKsI s.

Theorem hc_init : forall s extra c s1, InvI s -> Forall (fun b => 0 <= b < 256) extra -> zs_in (d_strm s) = [] ->
  (extra <> [] \/ fl = Z_FINISH) ->
  deflate fl (next_call_rt s (zs_in (d_strm s) ++ extra) R) = DfRet c s1 -> CallFacts (InvC J fl) fl R s extra c s1.
Proof using J fl R HR Hfl JK JV.
  intros s extra c s1 Hs Hex Hin Hpc E.
  destruct Hs as (Js & (Is & Ls & Gs & Mc & Z0 & Si & Qs & To & Ti)).
  assert (Vs : 0 <= bw_valid (ts_bw (d_ts s)) <= 16).
  { apply JV; [exact Js|]. intros (H & _). destruct Si as [S|S]; rewrite S in H; discriminate H. }
  assert (Sts : rkSt s) by (unfold rkSt; destruct Si as [S|S]; [left | right; left]; exact S).
  assert (Fs : FC fl s) by (intros H; destruct Si as [S|S]; rewrite S in H; discriminate H).
  set (t0 := next_call_rt s (zs_in (d_strm s) ++ extra) R) in E.
  assert (At0 : zs_availout (d_strm t0) = R) by reflexivity.
  assert (Ft0 : FC fl t0)
    by (intros H; change (d_status t0) with (d_status s) in H; destruct Si as [S|S]; rewrite S in H; discriminate H).
  assert (Dt0 : DR t0).
  { split; [exact Is|]. split; [exact Ls|]. split; [exact Gs|]. split; [exact Vs|].
    split; [rewrite At0; lia|]. split; [exact Mc|].
    intros H. destruct (Z0 H) as (V & B & L). exact (conj (proj2 V) (conj B L)). }
  assert (GWs : GW s).
  { pose proof Ls as (Gk & W1 & W2 & W3 & W4). pose proof Gs as (Gw & Gp). unfold GW, SV. repeat split; lia. }
  assert (GWt : GW t0) by exact GWs.
  assert (Fr : d_status t0 = FINISH_STATE -> fl = Z_FINISH /\ ls_lookahead (d_ls t0) = 0)
    by (intros H; destruct (Fs H) as (Ff & _ & L0); split; [exact Ff | exact L0]).
  destruct (call_rank fl t0 c s1 Hfl Is GWt Sts Fr E) as (I1 & _ & _ & _ & _).
  destruct (call_keep fl t0 c s1 Hfl Dt0 Sts Ft0 E) as (L1 & C1 & M1 & Z1 & St1 & F1 & _).
  destruct (call_fill fl t0 c s1 Hfl Dt0 (fun H => conj (proj1 (Ft0 H)) (proj1 (proj2 (Ft0 H)))) E) as (FF1 & FF2).
  destruct (call_oi fl t0 c s1 Is GWt ltac:(rewrite At0; lia) E) as ((m & Hm) & (k & Hk) & Ro).
  assert (Bu1 : d_status s1 = BUSY_STATE \/ d_status s1 = FINISH_STATE).
  { apply (init_status fl t0 c s1 Hfl Dt0 Qs Si ltac:(rewrite At0; lia)); [|exact E].
    change (zs_in (d_strm t0)) with (zs_in (d_strm s) ++ extra). rewrite Hin. cbn [app].
    destruct Hpc as [N|Ff]; [left; exact N | right; exact Ff]. }
  assert (Inv1 : InvC J fl s1).
  { split; [exact (JK s extra c s1 Js Hex E)|]. split; [exact I1|]. split; [exact L1|].
    split; [rewrite C1; exact Gs|]. split; [rewrite C1; exact M1|]. split; [rewrite C1; exact Z1|].
    split; [exact St1|]. split; [exact F1|]. split; [exact Bu1|].
    assert (To0 : zs_totalout (d_strm t0) = zlen (zs_out (d_strm t0))) by exact To.
    assert (Ti0 : zs_totalin (d_strm t0) = zlen (zs_done (d_strm t0))) by exact Ti.
    destruct (D4dTot3.call_ot fl t0 c s1 Is GWt ltac:(rewrite At0; lia) E) as (_ & Tt).
    destruct (Tt ltac:(rewrite At0; lia)) as (TO1 & TI1). split; lia. }
  destruct (Ro ltac:(rewrite At0; lia)) as (A1 & A2 & A3).
  unfold CallFacts. cbv zeta.
  split; [exact Is|]. split; [exact GWt|]. split; [exact Sts|]. split; [exact Fr|].
  split; [destruct Ls as (_ & _ & _ & W3 & _); exact W3|].
  split; [exact Inv1|].
  split; [destruct L1 as (_ & _ & _ & W3 & _); exact W3|].
  split; [pose proof (invc_v J fl JV s1 Inv1); lia|].
  split; [exists k; exact Hk|].
  split; [exists m; exact Hm|].
  split; [exact A3|]. split; [exact A1|]. split; [exact FF1 | exact FF2].
Qed.

Theorem init_step_ends : mbits fl < 8 * R -> forall s extra, InvI s -> Forall (fun b => 0 <= b < 256) extra ->
  zs_in (d_strm s) = [] -> (extra <> [] \/ fl = Z_FINISH) ->
  exists fuel x s' o, rt_dstep fuel s (zs_in (d_strm s) ++ extra) fl R 0 = ROk (x, s', o) /\ StepOut (InvC J fl) fl s' x.
Proof using J fl R HR Hfl JK JV.
  intros HRm s extra Hi Hex Hin Hpc.
  exact (init_ends (InvC J fl) (Inv0C J fl) InvI fl R HR HRm Hfl (hc_cls J fl R HR Hfl JK JV) hc_init s extra Hi Hex
           Hin Hpc).
Qed.

End ClsI.
