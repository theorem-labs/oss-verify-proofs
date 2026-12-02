(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.I4bCore — one call at its own flush against its big twin at Z_NO_FLUSH (pc-inflate,           ;
             I4b)

                              with the call's loop at [fl] (the big twin's run stays at Z_NO_FLUSH):
    - a trip at [fl] that runs IS the no-flush trip (ZL2/I4bExit's EXR), so the call's run up to its last trip
      is a no-flush run ([steps_fl_nf]);
    - the last trip leaves at [V']. By ZL2/UB.ZL2.I4bMatch.exit_match it is matched by the big trip at [fl] (then the big
      trip leaves at the partner, by exit_partner: the big run either ends there, or goes on from it), or the
      no-flush trip makes the same leave (then call_core's own argument: the end, or a starved leave restarted by
      R2/UB.R2.ZRestart6.dispatch_restart).
    The conclusion is call_core's, with the last trip at [fl]; [HIC] (the big trip keeps the six call fields) comes
    from KEEP and OF at [fl] (ZL2/I4bTrav). NEW. *)

From Stdlib Require Import ZArith List Bool Lia Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarbBase.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvTab.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvLoop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTrack.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2a.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2W Require Import ZS2Defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2b.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsE.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZDisp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZLoop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZLoopW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bExit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bMatch.
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma step_fl_nf : forall fl w u, dispatch ivar_slow fl w = ARun tt u -> dispatch ivar_slow Z_NO_FLUSH w = ARun tt u.
Proof.
  intros fl w u E. destruct (dispatch_fl_exit ivar_slow fl w) as [X | (w' & X & _)]; rewrite E in X;
    [exact (eq_sym X) | discriminate X].
Qed.

Lemma ret_fl_nf : forall fl w rc u, dispatch ivar_slow fl w = ARet rc u ->
  dispatch ivar_slow Z_NO_FLUSH w = ARet rc u.
Proof.
  intros fl w rc u E. destruct (dispatch_fl_exit ivar_slow fl w) as [X | (w' & X & _)]; rewrite E in X;
    [exact (eq_sym X) | discriminate X].
Qed.

Lemma steps_fl_nf : forall fl w v, Steps ivar_slow fl w v -> Steps ivar_slow Z_NO_FLUSH w v.
Proof.
  intros fl w v H. induction H as [w | w u v Ed _ IH];
    [apply St_refl | exact (St_step _ _ _ _ _ (step_fl_nf fl w u Ed) IH)].
Qed.

Lemma stepsN_fl_nf : forall fl n w v, StepsN ivar_slow fl n w v -> StepsN ivar_slow Z_NO_FLUSH n w v.
Proof.
  intros fl n w v H. induction H as [w | n w u v Ed _ IH];
    [apply SN0 | exact (SNS _ _ n _ _ _ (step_fl_nf fl w u Ed) IH)].
Qed.

(** A state [P] whose no-flush trip is the trip of a big state [W] on the twin's path (or one trip before it), or
    that the trip of [W] runs into, sits on the twin's path: it reaches the twin's end, and every state it reaches
    the twin reaches. *)
Lemma on_path : forall y0 n ym yf W um P,
  StepsN ivar_slow Z_NO_FLUSH n y0 ym -> dispatch ivar_slow Z_NO_FLUSH ym = ALeave yf ->
  Steps ivar_slow Z_NO_FLUSH y0 um -> (W = um \/ dispatch ivar_slow Z_NO_FLUSH W = ARun tt um) ->
  (dispatch ivar_slow Z_NO_FLUSH W = dispatch ivar_slow Z_NO_FLUSH P
   \/ dispatch ivar_slow Z_NO_FLUSH W = ARun tt P) ->
  (exists m pm, StepsN ivar_slow Z_NO_FLUSH m P pm /\ dispatch ivar_slow Z_NO_FLUSH pm = ALeave yf)
  /\ (forall v, Steps ivar_slow Z_NO_FLUSH P v -> v = P \/ Steps ivar_slow Z_NO_FLUSH y0 v).
Proof.
  intros y0 n ym yf W um P SN Ed Su HW D.
  assert (Eym : Ends ivar_slow Z_NO_FLUSH ym) by (intros x; rewrite Ed; discriminate).
  destruct (before_end _ _ _ _ Su n ym SN Eym) as (j & _ & SNj).
  destruct HW as [-> | Du].
  - (* W = um, on the twin's path *)
    destruct D as [D | D].
    + inversion SNj as [w' H1 H2 | j' w' um1 v Ed1 SN1 H1 H2 H3]; subst.
      * split; [exists 0%nat, P; split; [apply SN0 | rewrite <- D; exact Ed]|].
        intros v Sp. inversion Sp as [w' H1 H2 | w' u1 v' Ed2 _ H1 H2]; subst; [left; reflexivity|].
        rewrite <- D, Ed in Ed2. discriminate Ed2.
      * split; [exists (S j'), ym; split; [exact (SNS _ _ j' _ um1 ym ltac:(rewrite <- D; exact Ed1) SN1) | exact Ed]|].
        intros v Sp. inversion Sp as [w' H1 H2 | w' u1 v' Ed2 Sp' H1 H2]; subst; [left; reflexivity|].
        right. rewrite <- D, Ed1 in Ed2. injection Ed2 as <-.
        exact (Steps_trans _ _ _ _ _ Su (St_step _ _ _ _ _ Ed1 Sp')).
    + inversion SNj as [w' H1 H2 | j' w' um1 v Ed1 SN1 H1 H2 H3]; subst.
      * rewrite Ed in D. discriminate D.
      * rewrite Ed1 in D. injection D as <-.
        split; [exists j', ym; split; [exact SN1 | exact Ed]|].
        intros v Sp. right. exact (Steps_trans _ _ _ _ _ Su (St_step _ _ _ _ _ Ed1 Sp)).
  - (* W one trip before um *)
    destruct D as [D | D].
    + split; [exists (S j), ym; split; [exact (SNS _ _ j _ um ym ltac:(rewrite <- D; exact Du) SNj) | exact Ed]|].
      intros v Sp. inversion Sp as [w' H1 H2 | w' u1 v' Ed2 Sp' H1 H2]; subst; [left; reflexivity|].
      right. rewrite <- D, Du in Ed2. injection Ed2 as <-. exact (Steps_trans _ _ _ _ _ Su Sp').
    + rewrite Du in D. injection D as <-.
      split; [exists j, ym; split; [exact SNj | exact Ed]|].
      intros v Sp. right. exact (Steps_trans _ _ _ _ _ Su Sp).
Qed.

(** A big state on the twin's path (or one trip before it) whose no-flush trip leaves: it leaves at the twin's end. *)
Lemma leave_end : forall y0 n ym yf W um P,
  StepsN ivar_slow Z_NO_FLUSH n y0 ym -> dispatch ivar_slow Z_NO_FLUSH ym = ALeave yf ->
  Steps ivar_slow Z_NO_FLUSH y0 um -> (W = um \/ dispatch ivar_slow Z_NO_FLUSH W = ARun tt um) ->
  dispatch ivar_slow Z_NO_FLUSH W = ALeave P -> P = yf.
Proof.
  intros y0 n ym yf W um P SN Ed Su HW D.
  assert (Eym : Ends ivar_slow Z_NO_FLUSH ym) by (intros x; rewrite Ed; discriminate).
  destruct HW as [-> | Du]; [| rewrite Du in D; discriminate D].
  assert (Eum : Ends ivar_slow Z_NO_FLUSH um) by (intros x; rewrite D; discriminate).
  pose proof (end_unique _ _ _ _ _ _ SN Eym Su Eum) as <-. rewrite Ed in D. injection D as <-. reflexivity.
Qed.

(** How the partner sits: its trip is the big state's trip, or the twin reaches it. *)
Lemma P_cases : forall y0 W um P, Steps ivar_slow Z_NO_FLUSH y0 um ->
  (W = um \/ dispatch ivar_slow Z_NO_FLUSH W = ARun tt um) ->
  (dispatch ivar_slow Z_NO_FLUSH W = dispatch ivar_slow Z_NO_FLUSH P \/ dispatch ivar_slow Z_NO_FLUSH W = ARun tt P) ->
  dispatch ivar_slow Z_NO_FLUSH P = dispatch ivar_slow Z_NO_FLUSH W \/ Steps ivar_slow Z_NO_FLUSH y0 P.
Proof.
  intros y0 W um P Su HW [D | D]; [left; exact (eq_sym D) | right].
  destruct HW as [-> | Du].
  - exact (Steps_trans _ _ _ _ _ Su (Steps_one _ _ _ _ D)).
  - rewrite Du in D. injection D as <-. exact Su.
Qed.

Section CoreF.
  Variable fl : Z.
  Notation NF := Z_NO_FLUSH.
  Hypothesis H_GZ : forall w, GZ w ->
    (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> GZ w1)
    /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> GZ w1).
  Hypothesis H_PRE : forall NI NO WN TOT0 w, 0 <= NO < 2 ^ 64 -> 0 <= NI < rt_bud -> pinv NI NO WN TOT0 w -> GZ w ->
    PRE w.

  Theorem call_coreF : forall NIs NOs WN TOT0 dI dO V0 y0 n ym yf stop V',
    pinv NIs NOs WN TOT0 V0 -> GZ V0 -> More dI dO V0 y0 ->
    StepsN ivar_slow NF n y0 ym -> dispatch ivar_slow NF ym = ALeave yf ->
    (forall Vm W w1, Steps ivar_slow NF V0 Vm -> More dI dO Vm W -> dispatch ivar_slow fl W = ALeave w1 ->
       IC6 (w_c W) (w_c w1)) ->
    inf_loop ivar_slow fl V0 = (stop, V') ->
    stop = SLeave /\
    (More dI dO V' yf
     \/ exists Vm W, Steps ivar_slow fl V0 Vm /\ dispatch ivar_slow fl Vm = ALeave V' /\ More dI dO Vm W
         /\ pinv NIs NOs WN TOT0 Vm /\ GZ Vm
         /\ (Steps ivar_slow NF y0 W
             \/ exists um w0, Steps ivar_slow NF y0 um /\ dispatch ivar_slow NF W = ARun tt um
                  /\ Steps ivar_slow NF y0 w0 /\ is_mode (w_s w0) <> LIT /\ dispatch ivar_slow NF w0 = ARun tt um)
         /\ (exists m pm, StepsN ivar_slow NF m (partner dI dO W V') pm
               /\ dispatch ivar_slow NF pm = ALeave yf)
         /\ (forall v, Steps ivar_slow NF (partner dI dO W V') v -> v = partner dI dO W V' \/ Steps ivar_slow NF y0 v)
         /\ (dispatch ivar_slow NF (partner dI dO W V') = dispatch ivar_slow NF W
             \/ Steps ivar_slow NF y0 (partner dI dO W V'))).
  Proof.
    intros NIs NOs WN TOT0 dI dO V0 y0 n ym yf stop V' PI G M SN Ed HIC E.
    pose proof PI as ((HI & HO) & _).
    assert (Eym : Ends ivar_slow NF ym) by (intros x; rewrite Ed; discriminate).
    (* the no-flush run from V0: pinv, and so Good, along it *)
    destruct (loop_answers ivar_slow NF NIs NOs WN TOT0 HI HO V0 PI) as (_ & _ & _ & HallN & _).
    assert (HG : forall W, Steps ivar_slow NF V0 W -> Good W).
    { intros W SW. exact (good_of _ _ _ _ W (HallN W SW) (GZ_steps H_GZ V0 W SW G)). }
    (* the call's loop at fl *)
    destruct (loop_answers ivar_slow fl NIs NOs WN TOT0 HI HO V0 PI)
      as (k & vm & SNv & _ & [(yv & Ev & El) | (rc & yv & Ev & El)]); rewrite E in El.
    2: { (* a return: the same trip at NF, so the twin returns too, but its run ends with a leave *)
      exfalso. injection El as -> <-.
      pose proof (steps_fl_nf fl _ _ (StepsN_Steps _ _ _ _ _ SNv)) as Sv.
      pose proof (ret_fl_nf fl vm rc V' Ev) as EvN.
      destruct (rel_steps NF dI dO V0 vm Sv HG y0 (or_introl M)) as (um & Su & R).
      destruct (rel_step_ret NF dI dO vm um rc V' R (HG vm Sv) EvN) as (u' & Eu & _).
      assert (Eum : Ends ivar_slow NF um) by (intros x; rewrite Eu; discriminate).
      pose proof (end_unique _ _ _ _ _ _ SN Eym Su Eum) as <-. rewrite Ed in Eu. discriminate Eu. }
    injection El as -> <-. split; [reflexivity|].
    pose proof (steps_fl_nf fl _ _ (StepsN_Steps _ _ _ _ _ SNv)) as Sv.
    destruct (rel_stepsW NF dI dO y0 V0 vm Sv HG y0 (St_refl _ _ _) (or_introl M)) as (um & Su & R).
    pose proof (HallN vm Sv) as PIm. pose proof (GZ_steps H_GZ V0 vm Sv G) as Gm.
    (* W: the big state More-related to vm (um itself, or the state one trip before it) *)
    assert (HWx : exists W, More dI dO vm W /\ (W = um \/ dispatch ivar_slow NF W = ARun tt um)
                  /\ (Steps ivar_slow NF y0 W
                      \/ exists um' w0, Steps ivar_slow NF y0 um' /\ dispatch ivar_slow NF W = ARun tt um'
                           /\ Steps ivar_slow NF y0 w0 /\ is_mode (w_s w0) <> LIT
                           /\ dispatch ivar_slow NF w0 = ARun tt um')).
    { destruct R as [Mm | (uv & w0 & Mv & Duv & Sw0 & Lw0 & Dw0)].
      - exists um. split; [exact Mm|]. split; [left; reflexivity | left; exact Su].
      - exists uv. split; [exact Mv|]. split; [right; exact Duv|].
        right. exists um, w0. split; [exact Su|]. split; [exact Duv|]. split; [exact Sw0|].
        split; [exact Lw0 | exact Dw0]. }
    destruct HWx as (W & MW & HWu & HWp).
    destruct (exit_match fl dI dO vm W V' MW (HG vm Sv) Ev) as [(u1 & Eu & M1) | EvN].
    - (* matched: the big trip at fl leaves at the partner *)
      destruct (exit_partner fl dI dO W V' u1 Eu M1 (HIC vm W u1 Sv MW Eu)) as (EP & [DL | DR]).
      + left. pose proof (leave_end y0 n ym yf W um _ SN Ed Su HWu DL) as Pyf. rewrite EP in Pyf.
        rewrite <- Pyf. exact M1.
      + right. destruct (on_path y0 n ym yf W um (partner dI dO W V') SN Ed Su HWu DR) as (PS & PP).
        exists vm, W. split; [exact (StepsN_Steps _ _ _ _ _ SNv)|]. split; [exact Ev|]. split; [exact MW|]. split; [exact PIm|].
        split; [exact Gm|]. split; [exact HWp|]. split; [exact PS|]. split; [exact PP|].
        exact (P_cases y0 W um _ Su HWu DR).
    - (* the no-flush trip makes the same leave: call_core's argument *)
      destruct (rel_step_leave NF dI dO vm um V' (RelW_Rel _ _ _ _ _ _ R) (HG vm Sv) EvN) as [(u' & Eu & M') | St].
      + left. assert (Eum : Ends ivar_slow NF um) by (intros x; rewrite Eu; discriminate).
        pose proof (end_unique _ _ _ _ _ _ SN Eym Su Eum) as <-. rewrite Ed in Eu. injection Eu as <-. exact M'.
      + right.
        pose proof (H_PRE NIs NOs WN TOT0 vm HO HI PIm Gm) as Pm.
        pose proof (dispatch_restart dI dO vm W V' MW Pm EvN) as DR.
        destruct (on_path y0 n ym yf W um (partner dI dO W V') SN Ed Su HWu (or_introl (eq_sym DR))) as (PS & PP).
        exists vm, W. split; [exact (StepsN_Steps _ _ _ _ _ SNv)|]. split; [exact Ev|]. split; [exact MW|]. split; [exact PIm|].
        split; [exact Gm|]. split; [exact HWp|]. split; [exact PS|]. split; [exact PP|]. left; exact DR.
  Qed.
End CoreF.

End RtBudS.
