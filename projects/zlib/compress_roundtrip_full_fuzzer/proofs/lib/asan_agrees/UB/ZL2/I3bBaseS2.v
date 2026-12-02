(* U twin of                 (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.I3bBaseS2 — made from ZL2/I3bBaseS.v by                        [futS2] reads a reference leave
    outside the distance arms (~ E4: TYPE, TYPEDO or LEN), for the raw stall at TYPEDO. The rest as I3bBaseS:
    FutOK at the slow machine for a call whose reference run leaves with Z_OK at TYPE or LEN (pc-inflate,           ;       ). The Z_OK twin of                     
    - As I3bBaseW.slow_locw: the slow run follows the reference run (I3bSimW.sim_runW), every slow state before
      its end has LocW, and the end [vk] leaves to [zf] with [DDm wl zf] (Z5Dead3.LK_dispatch), so [zf] is at
      TYPE or LEN like the reference leave [wl].
    - [futS]: FutOK W. At a LEN leave, FutOK asks for the offset. ZL2/I3bOffS gives it: along the slow run the
      offset stays at most W outside LENEXT, DIST, DISTEXT and BAD ([OffI]: LocW's MATCH and LEN clauses, and
      I3bOffS.trip_off / lit_off / trip_e4 for the other trips), and the trip into a LEN leave keeps it. *)

From Stdlib Require Import ZArith List Bool Lia Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateGarbBase.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateGarb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateInvKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateInvLoop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateInvApi.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateInvCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzI Require Import IRealS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.GzI.IRealSU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.ZRestart6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.ZS2e.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.R2 Require Import ZS2Defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.R2 Require Import ZS2Defs3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.R2 Require Import ZS2Defs4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.R2 Require Import ZS2Defs5.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.Z5Dead.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.Z5Dead2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.Z5Dead3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.Z5Split.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2.Z5Sim.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZTrack.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2a.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2d.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2iH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2l.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2m.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.R2W Require Import ZS2Defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2i.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZWinD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.R2W.ZS2n.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bLKO.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bS1P.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bLoopW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bSplitM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bSimW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bPreW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bBaseW.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bOffS.
Import ListNotations.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module OS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bOffS expanded *)

(** The offset along the slow run: at most W, outside the distance arms. *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition OffI (W : Z) (v : iw) : Prop :=
  is_mode (w_s v) = LENEXT \/ is_mode (w_s v) = DIST \/ is_mode (w_s v) = DISTEXT \/ is_mode (w_s v) = BAD
  \/ is_offset (w_s v) <= W.

Lemma OffI_E4 : forall W v, OffI W v -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bOffS.E4 (w_s v) \/ is_offset (w_s v) <= W.
Proof.
  intros W v [H|[H|[H|[H|H]]]]; try (right; exact H); left; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bOffS.E4, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bOffS.E4b; rewrite H; reflexivity.
Qed.

Lemma E4_OffI : forall W v, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bOffS.E4 (w_s v) -> is_mode (w_s v) <> MATCH -> OffI W v.
Proof.
  intros W v H NM. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bOffS.E4, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bOffS.E4b in H. unfold OffI.
  destruct (Z.eqb_spec (is_mode (w_s v)) LENEXT) as [E|_]; [left; exact E|].
  destruct (Z.eqb_spec (is_mode (w_s v)) DIST) as [E|_]; [right; left; exact E|].
  destruct (Z.eqb_spec (is_mode (w_s v)) DISTEXT) as [E|_]; [right; right; left; exact E|].
  destruct (Z.eqb_spec (is_mode (w_s v)) MATCH) as [E|_]; [contradiction|].
  destruct (Z.eqb_spec (is_mode (w_s v)) BAD) as [E|_]; [right; right; right; left; exact E|].
  discriminate H.
Qed.

Lemma TL_not_E4 : forall s, (is_mode s = TYPE \/ is_mode s = LEN) -> ~ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bOffS.E4 s.
Proof. intros s [E|E] H; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bOffS.E4, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bOffS.E4b in H; rewrite E in H; discriminate H. Qed.

Theorem futS2 : forall W NI NO WN TOT0 y0 wl, 0 <= NI < rt_bud -> 0 <= NO < 2 ^ 64 -> WN <= 32768 ->
  pinv NI NO WN TOT0 y0 -> RefW W y0 ->
  inf_loop ivar_ref Z_NO_FLUSH y0 = (SLeave, wl) ->
  ~ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bOffS.E4 (w_s wl) -> is_offset (w_s y0) <= W ->
  FutOK W Z_NO_FLUSH y0.
Proof.
  intros W NI NO WN TOT0 y0 wl HI HO HW PI (R1 & R2 & R3) EL Hm Ho0.
  destruct (loop_answers ivar_ref Z_NO_FLUSH NI NO WN TOT0 HI HO y0 PI) as (k & rk & SNr & Hallr & Hend).
  destruct Hend as [(yf & Ed & El) | (rc & yf & Ed & El)]; rewrite EL in El; [| discriminate El].
  injection El as <-.
  destruct (sim_runW W (pinv NI NO WN TOT0) (fun r => Steps ivar_ref Z_NO_FLUSH y0 r)
              (fun r G M => R1 r G M) (fun r r' G => R2 r r' G)
              (fun r wm P G WM Mwm Hh Hl Hb E1 =>   (* [14]               RefW's fast clause takes bits < 8 *)
                 H_FASTW_of_pinv NI NO WN TOT0 HI HO HW W r wm P (WMIDm_WMID r wm WM) Mwm Hh Hl
                   (R3 r wm G WM Mwm Hh Hl Hb E1))
              y0 Hallr (fun r G => G) k rk SNr) as (M & vk & SNs & Pw & Dk).
  (* the slow run's end leaves too, to a state DDm-paired with the reference leave *)
  pose proof (ref_end_same rk (ALeave wl) ltac:(intros u; discriminate) Ed) as Es.
  pose proof (LK_dispatch Z_NO_FLUSH rk vk Dk) as R. rewrite Es in R.
  destruct (dispatch ivar_slow Z_NO_FLUSH vk) as [[] u2 | zf | rc u2] eqn:Ev; cbn in R; try contradiction.
  assert (Mrk : is_mode (w_s rk) = is_mode (w_s vk)) by exact (EQD_mode _ _ _ Dk).
  assert (Mz : is_mode (w_s wl) = is_mode (w_s zf)) by exact (EQD_mode _ _ _ R).
  assert (Mzf : ~ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bOffS.E4 (w_s zf)) by (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bOffS.E4, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bOffS.E4b in *; rewrite <- Mz; exact Hm).
  assert (Evk : Ends ivar_slow Z_NO_FLUSH vk) by (intros z; rewrite Ev; discriminate).
  assert (Nvk : forall u, dispatch ivar_slow Z_NO_FLUSH vk <> ARun tt u) by (intros u; rewrite Ev; discriminate).
  (* the states of the slow run: before its end, or its end *)
  assert (Path : forall i v, StepsN ivar_slow Z_NO_FLUSH i y0 v ->
                   ((i < M)%nat /\ LocW W Z_NO_FLUSH v) \/ (i = M /\ v = vk)).
  { intros i v Si. destruct (Nat.lt_ge_cases i M) as [Lt|Ge]; [left; split; [exact Lt | exact (Pw i v Lt Si)]|].
    right. replace i with (M + (i - M))%nat in Si by lia.
    pose proof (StepsN_split _ _ _ _ _ _ SNs Si) as Sk.
    destruct (i - M)%nat as [|j] eqn:Ej.
    - split; [lia | exact (StepsN_0_invG _ _ _ _ Sk)].
    - destruct (StepsN_S_firstG _ _ _ _ _ Sk) as (a & Ea & _). exfalso. exact (Nvk a Ea). }
  assert (MOKk : is_mode (w_s vk) = MATCH -> is_offset (w_s vk) <= W).
  { intros Mv. rewrite <- Mrk in Mv. rewrite <- (DDm_match_off rk vk Dk Mv).
    exact (R1 rk (StepsN_Steps _ _ _ _ _ SNr) Mv). }
  (* the offset along the run *)
  assert (OI : forall i v, StepsN ivar_slow Z_NO_FLUSH i y0 v -> OffI W v).
  { induction i as [|i IH]; intros v Si.
    - rewrite (StepsN_0_invG _ _ _ _ Si). right; right; right; right. exact Ho0.
    - destruct (StepsN_lastG _ _ _ _ _ Si) as (p & Sp & Ep).
      pose proof (IH p Sp) as Ip.
      destruct (Path i p Sp) as [(Lp & LWp) | (_ & Hp)].
      2:{ subst p. exfalso. exact (Nvk v Ep). }
      destruct (Z.eq_dec (is_mode (w_s v)) MATCH) as [MV|MV].
      { right; right; right; right.
        destruct (Path (S i) v Si) as [(_ & LWv) | (_ & ->)]; [exact (proj1 LWv MV) | exact (MOKk MV)]. }
      destruct (Z.eq_dec (is_mode (w_s v)) LEN) as [LV|LV].
      { right; right; right; right.
        destruct (Z.eq_dec (is_mode (w_s p)) LIT) as [LP|LP].
        - pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bOffS.lit_off Z_NO_FLUSH (is_offset (w_s p)) p LP eq_refl) as X.
          rewrite Ep in X. cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bOffS.rk2] in X. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bOffS.OFFP in X. rewrite X.
          destruct Ip as [H|[H|[H|[H|H]]]]; try (rewrite LP in H; discriminate H). exact H.
        - exact (proj2 LWp LP v Ep (or_introl LV)). }
      pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bOffS.trip_off Z_NO_FLUSH (is_offset (w_s p)) p eq_refl) as X.
      rewrite Ep in X. cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bOffS.rk2] in X.
      destruct X as [Xo | [X4 | XL]]; [| exact (E4_OffI W v X4 MV) | contradiction].
      destruct (OffI_E4 W p Ip) as [P4 | Po].
      + pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bOffS.trip_e4 Z_NO_FLUSH p P4) as Y. rewrite Ep in Y. cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bOffS.rk2] in Y.
        destruct Y as [Y4 | YL]; [exact (E4_OffI W v Y4 MV) | contradiction].
      + right; right; right; right. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bOffS.OFFP in Xo. rewrite Xo. exact Po. }
  (* the leave of the end *)
  assert (Pz : is_mode (w_s zf) <> BAD /\
               ((is_mode (w_s zf) = LEN \/ is_mode (w_s zf) = MATCH) -> is_offset (w_s zf) <= W)).
  { split; [intros Hb; apply Mzf; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bOffS.E4, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bOffS.E4b; rewrite Hb; reflexivity|].
    intros _. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bOffS.trip_off Z_NO_FLUSH (is_offset (w_s vk)) vk eq_refl) as X.
    rewrite Ev in X. cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bOffS.rk2] in X.
    destruct X as [Xo | X4]; [| exfalso; exact (Mzf X4)].
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bOffS.OFFP in Xo. rewrite Xo.
    destruct (OffI_E4 W vk (OI M vk SNs)) as [K4 | Ko]; [| exact Ko].
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bOffS.trip_e4 Z_NO_FLUSH vk K4) as Y. rewrite Ev in Y. cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bOffS.rk2] in Y.
    exfalso. exact (Mzf Y). }
  (* FutOK *)
  intros v Sv. destruct (Steps_StepsN _ _ _ _ Sv) as (i & Si).
  destruct (Path i v Si) as [(Lt & LWv) | (_ & ->)].
  - split; [exact (proj1 LWv)|].
    intros HL u' [Eu | Eu].
    + split.
      * intros Hb.
        assert (Su : Steps ivar_slow Z_NO_FLUSH y0 u')
          by exact (Steps_trans _ _ _ _ _ Sv (St_step _ _ _ _ _ Eu (St_refl _ _ _))).
        pose proof (disp_bad Z_NO_FLUSH u' Hb) as DB.
        assert (Eu' : Ends ivar_slow Z_NO_FLUSH u') by (intros z; rewrite DB; discriminate).
        pose proof (end_unique _ _ _ _ _ _ SNs Evk Su Eu') as Eyu.
        rewrite <- Eyu, Ev in DB. injection DB as EZ. rewrite EZ in Mzf. cbn [w_s wset_r] in Mzf.
        rewrite <- Eyu in Hb. apply Mzf. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bOffS.E4, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZL2.I3bOffS.E4b. rewrite Hb. reflexivity.
      * intros Hlm. exact (proj2 LWv HL u' Eu Hlm).
    + assert (Ev' : Ends ivar_slow Z_NO_FLUSH v) by (intros z; rewrite Eu; discriminate).
      pose proof (end_unique _ _ _ _ _ _ SNs Evk Sv Ev') as Eyv.
      rewrite <- Eyv, Ev in Eu. injection Eu as <-. exact Pz.
  - split; [exact MOKk|].
    intros _ u' [Eu | Eu]; [exfalso; exact (Nvk u' Eu)|].
    rewrite Ev in Eu. injection Eu as <-. exact Pz.
Qed.

End RtBudS.
