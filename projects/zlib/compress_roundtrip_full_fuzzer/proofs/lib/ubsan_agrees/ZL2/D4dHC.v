(** * ZL2.D4dHC —        D4d: loop_ends' per-call facts from a class's session invariant and its per-call keep.

    OWNER: g-residue (          ;           s1, D4d). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    Section [Cls]: a class gives a session invariant [J], kept by every harness call (any bytes, room R >= 1, flush fl
    in 0..5: J2's M2_keep, M2_keep0, M2_keep_x are exactly this), and the bits pending in 0..16 at its states that are
    not dead (J2: m2_open_wf, the bw_wf field of m2_open0, valid = 0 elsewhere).  Then [InvC] = J plus the light facts
    [LKs] meets D4dLoop's [HC] ([hc_cls]), with [Inv0C] = InvC and not FINISH_STATE as the states a step starts from;
    so a harness step from an [Inv0C] state ends ([step_ends]). *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.CresChain plain_halts.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.SwWin plain_halts.SwFill plain_halts.SwEv plain_halts.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.D4dRank plain_halts.ZL2.D4dTrip plain_halts.ZL2.D4dStored ubsan_agrees.ZL2.D4dCall ubsan_agrees.ZL2.D4dCall2 plain_halts.ZL2.D4dRoom
  ubsan_agrees.ZL2.D4dRoom2 ubsan_agrees.ZL2.D4dRoom3 ubsan_agrees.ZL2.D4dLoop plain_halts.ZL2.D4dDrain ubsan_agrees.ZL2.D4dDrain2 ubsan_agrees.ZL2.D4dDrain3 ubsan_agrees.ZL2.D4dKeep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2 Require D4dTot3.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Section Cls.
Variable J : DSt -> Prop.
Variable fl R : Z.
Hypothesis HR : 1 <= R.
Hypothesis Hfl : 0 <= fl <= 5.
Hypothesis JK : forall s extra c s1, J s -> Forall (fun b => 0 <= b < 256) extra ->
  deflate fl (next_call_rt s (zs_in (d_strm s) ++ extra) R) = DfRet c s1 -> J s1.
Hypothesis JV : forall s, J s -> ~ (d_status s = FINISH_STATE /\ zs_in (d_strm s) <> []) ->
  0 <= bw_valid (ts_bw (d_ts s)) <= 16.

Definition LKs (s : DSt) : Prop :=
  rkI s /\ LW s /\ GS (d_cfg s)
  /\ (dg_level (d_cfg s) <> 0 -> MLc (d_cfg s) (ls_matchlen (d_ls s)) (ls_lookahead (d_ls s)))
  /\ (dg_level (d_cfg s) = 0 ->
      0 <= bw_valid (ts_bw (d_ts s)) <= 16 /\ 0 <= ls_blockstart (d_ls s) /\ ls_lookahead (d_ls s) = 0)
  /\ rkSt s /\ FC fl s /\ (d_status s = BUSY_STATE \/ d_status s = FINISH_STATE)
  /\ zs_totalout (d_strm s) = zlen (zs_out (d_strm s)) /\ zs_totalin (d_strm s) = zlen (zs_done (d_strm s)).

Definition InvC (s : DSt) : Prop := J s /\ LKs s.
Definition Inv0C (s : DSt) : Prop := InvC s /\ d_status s <> FINISH_STATE.

Lemma invc_v : forall s, InvC s -> 0 <= bw_valid (ts_bw (d_ts s)) <= 16.
Proof using J fl JV.
  intros s (Js & (_ & _ & _ & _ & _ & _ & F & _)). apply JV; [exact Js|].
  intros (H & N). destruct (F H) as (_ & I & _). exact (N I).
Qed.

Theorem hc_cls : forall s extra c s1, InvC s -> Forall (fun b => 0 <= b < 256) extra ->
  (extra <> [] -> zs_in (d_strm s) = [] /\ Inv0C s) ->
  deflate fl (next_call_rt s (zs_in (d_strm s) ++ extra) R) = DfRet c s1 -> CallFacts InvC fl R s extra c s1.
Proof using J fl R HR Hfl JK JV.
  intros s extra c s1 Hs Hex Hnew E. pose proof (invc_v s Hs) as Vs.
  destruct Hs as (Js & (Is & Ls & Gs & Mc & Z0 & Sts & Fs & Bs & To & Ti)).
  set (t0 := next_call_rt s (zs_in (d_strm s) ++ extra) R) in E.
  assert (At0 : zs_availout (d_strm t0) = R) by reflexivity.
  assert (Ft0 : FC fl t0).
  { intros H. destruct (Fs H) as (Ff & I0 & L0). split; [exact Ff|]. split; [|exact L0].
    change (zs_in (d_strm t0)) with (zs_in (d_strm s) ++ extra). rewrite I0. cbn [app].
    destruct extra as [|b r]; [reflexivity|]. exfalso. destruct (Hnew ltac:(discriminate)) as (_ & (_ & N)). exact (N H). }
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
  destruct (call_keep fl t0 c s1 Hfl Dt0 Sts Ft0 E) as (L1 & C1 & M1 & Z1 & St1 & F1 & Bu1).
  destruct (call_fill fl t0 c s1 Hfl Dt0 (fun H => conj (proj1 (Ft0 H)) (proj1 (proj2 (Ft0 H)))) E) as (FF1 & FF2).
  destruct (call_oi fl t0 c s1 Is GWt ltac:(rewrite At0; lia) E) as ((m & Hm) & (k & Hk) & Ro).
  assert (Inv1 : InvC s1).
  { split; [exact (JK s extra c s1 Js Hex E)|]. split; [exact I1|]. split; [exact L1|].
    split; [rewrite C1; exact Gs|]. split; [rewrite C1; exact M1|]. split; [rewrite C1; exact Z1|].
    split; [exact St1|]. split; [exact F1|]. split; [exact (Bu1 Bs)|].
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
  split; [pose proof (invc_v s1 Inv1); lia|].
  split; [exists k; exact Hk|].
  split; [exists m; exact Hm|].
  split; [exact A3|]. split; [exact A1|]. split; [exact FF1 | exact FF2].
Qed.

Theorem step_ends : mbits fl < 8 * R -> forall s extra, Inv0C s -> Forall (fun b => 0 <= b < 256) extra ->
  zs_in (d_strm s) = [] ->
  exists fuel x s' o, rt_dstep fuel s (zs_in (d_strm s) ++ extra) fl R 0 = ROk (x, s', o) /\ StepOut InvC fl s' x.
Proof using J fl R HR Hfl JK JV.
  intros HRm s extra (Is0 & N0) Hex Hin.
  pose proof loop_ends as LE. specialize (LE InvC Inv0C fl R).
  eapply LE; first [exact HR | exact HRm | exact Hfl | exact hc_cls | exact Is0 | exact Hex
                   | exact (fun _ => conj Hin (conj Is0 N0)) | (unfold RT_STALL_MAX; lia) | reflexivity].
Qed.

End Cls.
