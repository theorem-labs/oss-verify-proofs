(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2W.ZFutT — the distance bound passes from the partner run to the twin it is tracked against
      (pc-inflate,           ; I4a). NEW.

    In ZTrack3's lockstep, the partner run [u0] carries [FutOK D] (every MATCH state at most [D] back, every trip
    but LIT's [RestOK]). [fut_transfer]: under the same section hypotheses, the twin [y0] carries it too. The twin's
    states are of two kinds:
    - synced with a partner state ([RXQ]): mode and offset agree, and ZTrack3's [step3] matches the twin's trip
      with the partner's, so the partner's [RestOK] gives the twin's;
    - inside a stutter ([MSteps] to a state [ys] related to a partner state [us]): at MATCH, and MATCH keeps the
      offset ([match_trip_offset]); [us] ends a partner trip from a non-LIT state ([POK_fwd]), so it is not BAD and
      is at most [D] back, and so is [ys], and so is every state before it ([POK_back]).
    A LIT trip never ends at MATCH ([lit_run]), so a stutter never starts from LIT. *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvTab.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistDisp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTrack.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistHC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistCK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZDisp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZMatchM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistRM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZWinD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTrack3.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Local Ltac nm M := rewrite M; cbv; discriminate.

(** The end of a trip, as [RestOK] sees it. *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition POK (D : Z) (v : iw) : Prop :=
  is_mode (w_s v) <> BAD /\ ((is_mode (w_s v) = LEN \/ is_mode (w_s v) = MATCH) -> is_offset (w_s v) <= D).

Lemma relh_mo : forall a b y u, RelH a b y u ->
  is_mode (w_s y) = is_mode (w_s u) /\ is_offset (w_s y) = is_offset (w_s u).
Proof. intros a b y u R. rewrite (rh_s _ _ _ _ R). split; reflexivity. Qed.

Lemma relhc_mo : forall a b y u, RelHC a b y u ->
  is_mode (w_s y) = is_mode (w_s u) /\ is_offset (w_s y) = is_offset (w_s u).
Proof. intros a b y u R. rewrite (rc_s _ _ _ _ R). split; reflexivity. Qed.

Lemma rx_mo : forall a b y u, UB.R2.ZHistCK.RX a b y u ->
  is_mode (w_s y) = is_mode (w_s u) /\ is_offset (w_s y) = is_offset (w_s u).
Proof. intros a b y u [R | R]; [exact (relh_mo _ _ _ _ R) | exact (relhc_mo _ _ _ _ R)]. Qed.

Lemma rxq_mo : forall a b y u, RXQ a b y u ->
  is_mode (w_s y) = is_mode (w_s u) /\ is_offset (w_s y) = is_offset (w_s u).
Proof. intros a b y u [R | (R & _)]; [exact (relh_mo _ _ _ _ R) | exact (relhc_mo _ _ _ _ R)]. Qed.

Lemma mo_POK : forall D y u, is_mode (w_s y) = is_mode (w_s u) -> is_offset (w_s y) = is_offset (w_s u) ->
  POK D u -> POK D y.
Proof. intros D y u Em Eo (NB & Lo). unfold POK. rewrite Em, Eo. split; [exact NB | exact Lo]. Qed.

Lemma mo_MOK : forall D y u, is_mode (w_s y) = is_mode (w_s u) -> is_offset (w_s y) = is_offset (w_s u) ->
  MOK D u -> MOK D y.
Proof. intros D y u Em Eo H. unfold MOK in *. rewrite Em, Eo. exact H. Qed.

Lemma POK_MOK : forall D v, POK D v -> MOK D v.
Proof. intros D v (_ & Lo) Hm. apply Lo. right. exact Hm. Qed.

Lemma msteps_inv : forall fl x ys, MSteps ivar_slow fl x ys ->
  x = ys \/ (is_mode (w_s x) = MATCH /\ exists x1, dispatch ivar_slow fl x = ARun tt x1 /\ MSteps ivar_slow fl x1 ys).
Proof.
  intros fl x ys H. destruct H as [v | v v1 v' Hm Ed H1]; [left; reflexivity|].
  right. split; [exact Hm | exists v1; split; [exact Ed | exact H1]].
Qed.

(** Every state of a stutter is as good as its end. *)
Lemma POK_back : forall D fl x ys, MSteps ivar_slow fl x ys -> POK D ys -> POK D x.
Proof.
  intros D fl x ys H. induction H as [v | v v1 v' Hm Ed _ IH]; intros P; [exact P|].
  destruct (IH P) as (NB & Lo).
  destruct (match_trip_offset fl v v1 Hm (or_introl Ed)) as (Eo & Hmo).
  split; [nm Hm|].
  intros _. rewrite <- Eo. apply Lo. destruct Hmo as [M|[M|M]]; [right; exact M | left; exact M | contradiction].
Qed.

(** On a run with [FutOK], the end of a stutter is as good as its start. *)
Lemma POK_fwd : forall D fl x us, MSteps ivar_slow fl x us -> FutOK D fl x -> POK D x -> POK D us.
Proof.
  intros D fl x us H. induction H as [v | v v1 v' Hm Ed _ IH]; intros F P; [exact P|].
  apply IH; [exact (FutOK_step _ _ _ _ F Ed)|].
  destruct (F v (St_refl _ _ _)) as (_ & Ro).
  exact (Ro ltac:(nm Hm) v1 (or_introl Ed)).
Qed.

(** A trip from LIT that runs does not end at MATCH. *)
Lemma lit_run : forall fl w w', is_mode (w_s w) = LIT -> dispatch ivar_slow fl w = ARun tt w' ->
  is_mode (w_s w') <> MATCH.
Proof.
  intros fl w w' Hm E. rewrite (dispatch_sel fl w), Hm in E. change (sel fl LIT) with arm_LIT in E.
  unfold arm_LIT, abind, gr, gs, uc, ur, aleave, set_mode, us in E.
  destruct (ir_left (w_r w) =? 0); cbn in E; [discriminate E | injection E as <-; cbv; discriminate].
Qed.

Section Fut.
  Variables (D fl a b : Z) (y0 u0 : iw).
  Hypothesis HQ : forall y u, Steps ivar_slow fl y0 y -> Steps ivar_slow fl u0 u -> RelH a b y u ->
    is_mode (w_s y) <> LENGTH -> QH D a b y u.
  Hypothesis HCV : forall y u, Steps ivar_slow fl y0 y -> Steps ivar_slow fl u0 u -> RelH a b y u ->
    is_mode (w_s y) = LENGTH -> RelHC a b y u.
  Hypothesis HF : FutOK D fl u0.

  (** A twin state is synced with a partner state, or inside a stutter whose partner end is good. *)
  Definition FI (v : iw) : Prop :=
    Steps ivar_slow fl y0 v /\
    ((exists u, Steps ivar_slow fl u0 u /\ RXQ a b v u)
     \/ (exists ys us, MSteps ivar_slow fl v ys /\ Steps ivar_slow fl u0 us /\ RelH a b ys us /\ POK D us)).

  Lemma fi_sync : forall v u, Steps ivar_slow fl y0 v -> Steps ivar_slow fl u0 u -> RXQ a b v u ->
    MOK D v /\ (is_mode (w_s v) <> LIT -> RestOK D (dispatch ivar_slow fl) v).
  Proof.
    intros v u Hy Hu R.
    destruct (rxq_mo a b v u R) as (Em & Eo).
    destruct (HF u Hu) as (Mu & Ru).
    split; [exact (mo_MOK D v u Em Eo Mu)|].
    intros NL. assert (NLu : is_mode (w_s u) <> LIT) by (rewrite <- Em; exact NL).
    specialize (Ru NLu).
    destruct (step3 D fl a b y0 u0 HQ HCV HF v u Hy Hu R) as (S3l & _ & S3a).
    intros v' [E | E].
    - destruct (S3a v' E) as (u1 & Eu & [(ys & us & MSy & MSu & Rs) | (Rc & _)]).
      + assert (Hu1 : Steps ivar_slow fl u0 u1) by exact (Steps_trans _ _ _ _ _ Hu (Steps_one _ _ _ _ Eu)).
        pose proof (POK_fwd D fl u1 us MSu (FutOK_steps D fl u0 u1 HF Hu1) (Ru u1 (or_introl Eu))) as Pus.
        destruct (relh_mo _ _ _ _ Rs) as (Em' & Eo').
        exact (POK_back D fl v' ys MSy (mo_POK D ys us Em' Eo' Pus)).
      + destruct (relhc_mo _ _ _ _ Rc) as (Em' & Eo').
        exact (mo_POK D v' u1 Em' Eo' (Ru u1 (or_introl Eu))).
    - destruct (S3l v' E) as (uf & Eu & Rf).
      destruct (rx_mo _ _ _ _ Rf) as (Em' & Eo').
      exact (mo_POK D v' uf Em' Eo' (Ru uf (or_intror Eu))).
  Qed.

  Lemma fi_next_sync : forall v u v1, Steps ivar_slow fl y0 v -> Steps ivar_slow fl u0 u -> RXQ a b v u ->
    dispatch ivar_slow fl v = ARun tt v1 ->
    (exists u', Steps ivar_slow fl u0 u' /\ RXQ a b v1 u')
    \/ (exists ys us, MSteps ivar_slow fl v1 ys /\ Steps ivar_slow fl u0 us /\ RelH a b ys us /\ POK D us).
  Proof.
    intros v u v1 Hy Hu R E.
    destruct (step3 D fl a b y0 u0 HQ HCV HF v u Hy Hu R) as (_ & _ & S3a).
    destruct (S3a v1 E) as (u1 & Eu & [(ys & us & MSy & MSu & Rs) | (Rc & Qc)]).
    - assert (Hu1 : Steps ivar_slow fl u0 u1) by exact (Steps_trans _ _ _ _ _ Hu (Steps_one _ _ _ _ Eu)).
      assert (Hus : Steps ivar_slow fl u0 us) by exact (Steps_trans _ _ _ _ _ Hu1 (MSteps_Steps _ _ _ _ MSu)).
      destruct (msteps_inv fl v1 ys MSy) as [<- | (Hm1 & _)].
      + left. exists us. split; [exact Hus | left; exact Rs].
      + right. exists ys, us. split; [exact MSy|]. split; [exact Hus|]. split; [exact Rs|].
        assert (NL : is_mode (w_s v) <> LIT) by (intros L; exact (lit_run fl v v1 L E Hm1)).
        destruct (rxq_mo a b v u R) as (Em & _).
        assert (NLu : is_mode (w_s u) <> LIT) by (rewrite <- Em; exact NL).
        destruct (HF u Hu) as (_ & Ru).
        exact (POK_fwd D fl u1 us MSu (FutOK_steps D fl u0 u1 HF Hu1) (Ru NLu u1 (or_introl Eu))).
    - left. exists u1. split; [exact (Steps_trans _ _ _ _ _ Hu (Steps_one _ _ _ _ Eu)) | right; split; assumption].
  Qed.

  Lemma fi_step : forall v v1, FI v -> dispatch ivar_slow fl v = ARun tt v1 -> FI v1.
  Proof.
    intros v v1 (Hy & H) E. split; [exact (Steps_trans _ _ _ _ _ Hy (Steps_one _ _ _ _ E))|].
    destruct H as [(u & Hu & R) | (ys & us & MS & Hus & Rs & Pus)].
    - exact (fi_next_sync v u v1 Hy Hu R E).
    - destruct (msteps_inv fl v ys MS) as [<- | (Hm & v1' & Ed & MS1)].
      + exact (fi_next_sync v us v1 Hy Hus (or_introl Rs) E).
      + rewrite Ed in E. injection E as E'. subst v1'. right. exists ys, us.
        split; [exact MS1 | split; [exact Hus | split; [exact Rs | exact Pus]]].
  Qed.

  Lemma fi_ok : forall v, FI v -> MOK D v /\ (is_mode (w_s v) <> LIT -> RestOK D (dispatch ivar_slow fl) v).
  Proof.
    intros v (Hy & [(u & Hu & R) | (ys & us & MS & Hus & Rs & Pus)]).
    - exact (fi_sync v u Hy Hu R).
    - destruct (msteps_inv fl v ys MS) as [<- | (Hm & v1 & Ed & MS1)].
      + exact (fi_sync v us Hy Hus (or_introl Rs)).
      + destruct (relh_mo _ _ _ _ Rs) as (Em & Eo).
        pose proof (mo_POK D ys us Em Eo Pus) as Pys.
        split; [exact (POK_MOK D v (POK_back D fl v ys MS Pys))|].
        intros _ v' [E | E]; rewrite Ed in E; [injection E as E'; subst v' | discriminate E].
        exact (POK_back D fl v1 ys MS1 Pys).
  Qed.

  Lemma fi_all : forall v w, Steps ivar_slow fl v w -> FI v -> FI w.
  Proof.
    intros v w H. induction H as [v | v x w E _ IH]; intros F; [exact F | exact (IH (fi_step v x F E))].
  Qed.

  (** The transfer. *)
  Theorem fut_transfer : RXQ a b y0 u0 -> FutOK D fl y0.
  Proof.
    intros R v Hv.
    assert (F0 : FI y0) by (split; [apply St_refl | left; exists u0; split; [apply St_refl | exact R]]).
    destruct (fi_ok v (fi_all y0 v Hv F0)) as (M & Ro). split; [exact M | exact Ro].
  Qed.
End Fut.

End RtBudS.
