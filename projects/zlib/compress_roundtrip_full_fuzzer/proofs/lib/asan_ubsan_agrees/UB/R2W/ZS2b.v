(* U twin of            (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* R2W twin of           (md5                                 ), pc-inflate           , I4a; module paths only *)
(** * R2.ZS2b — one call against its big twin (pc-inflate,           ; Z1's S2, piece 4)

    [call_core]: a call [V0] More-related to its big twin [y0], whose run ends with a leave at [yf]:
    - the call's loop leaves (it never returns, and the fuel never runs out);
    - either the call reached the twin's end ([More V' yf]),
    - or it left starved at [V'] after a trip from [Vm]. Then the partner [P] of [V'] (V' with the twin's input and
      room) runs into the twin's run (layer 3) and ends at [yf] too.
    The per-run facts come from        's [pinv] and the gzip invariant [GZ] (       's piece 3a', a hypothesis here
    until it lands). *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsE.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZDisp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZLoop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZLoopW.
Import ListNotations.
Local Open Scope Z_scope.

Notation NF := Z_NO_FLUSH.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma rng_of_pinv : forall NI NO WN TOT0 w, pinv NI NO WN TOT0 w -> match_rng w.
Proof.
  intros NI NO WN TOT0 [s c r] ((HI & HO) & LR & _). apply LRNGq_iff in LR.
  destruct LR as (SR & _ & RI & _ & _). unfold SRNGq in SR. unfold RINV in RI. unfold match_rng. cbn [w_s w_r].
  decompose [and] SR. decompose [and] RI. repeat split; lia.
Qed.

Section Core.
  Hypothesis H_GZ : forall w, GZ w ->
    (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> GZ w1)
    /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> GZ w1).
  Hypothesis H_PRE : forall NI NO WN TOT0 w, 0 <= NO < 2 ^ 64 -> 0 <= NI < rt_bud -> pinv NI NO WN TOT0 w -> GZ w ->
    PRE w.

  Lemma GZ_steps : forall v v', Steps ivar_slow NF v v' -> GZ v -> GZ v'.
  Proof.
    intros v v' H. induction H as [v | v u v' Ed _ IH]; intros G; [exact G|].
    apply IH. exact (proj1 (H_GZ v G) u Ed).
  Qed.

  Lemma good_of : forall NI NO WN TOT0 w, pinv NI NO WN TOT0 w -> GZ w -> Good w.
  Proof.
    intros NI NO WN TOT0 w PI (_ & _ & D1 & D2 & _). split; [exact (rng_of_pinv _ _ _ _ w PI)|]. split; assumption.
  Qed.

  Theorem call_core : forall NIs NOs WN TOT0 dI dO V0 y0 n ym yf stop V',
    pinv NIs NOs WN TOT0 V0 -> GZ V0 -> More dI dO V0 y0 ->
    StepsN ivar_slow NF n y0 ym -> dispatch ivar_slow NF ym = ALeave yf ->
    inf_loop ivar_slow NF V0 = (stop, V') ->
    stop = SLeave /\
    (More dI dO V' yf
     \/ exists Vm W, Steps ivar_slow NF V0 Vm /\ dispatch ivar_slow NF Vm = ALeave V' /\ More dI dO Vm W
         /\ pinv NIs NOs WN TOT0 Vm /\ GZ Vm
         /\ (Steps ivar_slow NF y0 W
             \/ exists um w0, Steps ivar_slow NF y0 um /\ dispatch ivar_slow NF W = ARun tt um
                  /\ Steps ivar_slow NF y0 w0 /\ is_mode (w_s w0) <> LIT /\ dispatch ivar_slow NF w0 = ARun tt um)
         /\ (exists m pm, StepsN ivar_slow NF m (partner dI dO W V') pm
               /\ dispatch ivar_slow NF pm = ALeave yf)
         /\ (forall v, Steps ivar_slow NF (partner dI dO W V') v -> v = partner dI dO W V' \/ Steps ivar_slow NF y0 v)).
  Proof.
    intros NIs NOs WN TOT0 dI dO V0 y0 n ym yf stop V' PI G M SN Ed E.
    pose proof PI as ((HI & HO) & _).
    assert (Eym : Ends ivar_slow NF ym) by (intros x; rewrite Ed; discriminate).
    destruct (loop_answers ivar_slow NF NIs NOs WN TOT0 HI HO V0 PI)
      as (k & vm & SNv & Hall & [(yv & Ev & El) | (rc & yv & Ev & El)]); rewrite E in El.
    2: { (* a return of the call: the twin returns too, but its run ends with a leave *)
      exfalso. injection El as -> <-.
      assert (HG : forall W, Steps ivar_slow NF V0 W -> Good W).
      { intros W SW. exact (good_of _ _ _ _ W (Hall W SW) (GZ_steps V0 W SW G)). }
      destruct (rel_steps NF dI dO V0 vm (StepsN_Steps _ _ _ _ _ SNv) HG y0 (or_introl M)) as (um & Su & R).
      destruct (rel_step_ret NF dI dO vm um rc V' R (HG vm (StepsN_Steps _ _ _ _ _ SNv)) Ev) as (u' & Eu & _).
      assert (Eum : Ends ivar_slow NF um) by (intros x; rewrite Eu; discriminate).
      pose proof (end_unique _ _ _ _ _ _ SN Eym Su Eum) as <-. rewrite Ed in Eu. discriminate Eu. }
    injection El as -> <-. split; [reflexivity|].
    assert (HG : forall W, Steps ivar_slow NF V0 W -> Good W).
    { intros W SW. exact (good_of _ _ _ _ W (Hall W SW) (GZ_steps V0 W SW G)). }
    pose proof (StepsN_Steps _ _ _ _ _ SNv) as Sv.
    destruct (rel_stepsW NF dI dO y0 V0 vm Sv HG y0 (St_refl _ _ _) (or_introl M)) as (um & Su & R).
    destruct (rel_step_leave NF dI dO vm um V' (RelW_Rel _ _ _ _ _ _ R) (HG vm Sv) Ev) as [(u' & Eu & M') | St].
    - (* the twin's leave too: its end *)
      left. assert (Eum : Ends ivar_slow NF um) by (intros x; rewrite Eu; discriminate).
      pose proof (end_unique _ _ _ _ _ _ SN Eym Su Eum) as <-. rewrite Ed in Eu. injection Eu as <-. exact M'.
    - (* starved: restart at the partner *)
      right.
      pose proof (Hall vm Sv) as PIm. pose proof (GZ_steps V0 vm Sv G) as Gm.
      pose proof (H_PRE NIs NOs WN TOT0 vm HO HI PIm Gm) as Pm.
      destruct (before_end _ _ _ _ Su n ym SN Eym) as (j & Hj & SNj).
      destruct R as [Mm | (uv & w0 & Mv & Duv & Sw0 & Lw0 & Dw0)].
      + (* W := um, on the twin's path *)
        exists vm, um. split; [exact Sv|]. split; [exact Ev|]. split; [exact Mm|]. split; [exact PIm|].
        split; [exact Gm|]. split; [left; exact Su|].
        pose proof (dispatch_restart dI dO vm um V' Mm Pm Ev) as DR.
        inversion SNj as [w' H1 H2 | j' w' um1 v Ed1 SN1 H1 H2 H3]; subst.
        * (* um is the twin's end *)
          split.
          -- exists 0%nat, (partner dI dO ym V'). split; [apply SN0 | rewrite DR; exact Ed].
          -- intros v Sp. inversion Sp as [w' H1 H2 | w' u1 v' Ed2 _ H1 H2]; subst; [left; reflexivity|].
             rewrite DR, Ed in Ed2. discriminate Ed2.
        * split.
          -- exists (S j'), ym. split; [exact (SNS _ _ j' _ um1 ym ltac:(rewrite DR; exact Ed1) SN1) | exact Ed].
          -- intros v Sp. inversion Sp as [w' H1 H2 | w' u1 v' Ed2 Sp' H1 H2]; subst; [left; reflexivity|].
             right. rewrite DR, Ed1 in Ed2. injection Ed2 as <-.
             exact (Steps_trans _ _ _ _ _ Su (St_step _ _ _ _ _ Ed1 Sp')).
      + (* W := uv, one trip before um *)
        exists vm, uv. split; [exact Sv|]. split; [exact Ev|]. split; [exact Mv|]. split; [exact PIm|].
        split; [exact Gm|].
        split; [right; exists um, w0; split; [exact Su|]; split; [exact Duv|]; split; [exact Sw0|];
                split; [exact Lw0 | exact Dw0]|].
        pose proof (dispatch_restart dI dO vm uv V' Mv Pm Ev) as DR. rewrite Duv in DR.
        split.
        * exists (S j), ym. split; [exact (SNS _ _ j _ um ym DR SNj) | exact Ed].
        * intros v Sp. inversion Sp as [w' H1 H2 | w' u1 v' Ed2 Sp' H1 H2]; subst; [left; reflexivity|].
          right. rewrite DR in Ed2. injection Ed2 as <-. exact (Steps_trans _ _ _ _ _ Su Sp').
  Qed.
End Core.

End RtBudS.
