(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* R2W twin of              (md5                                 ), pc-inflate           , I4a; module paths only *)
(** * R2.ZTrack3 — layer 2 over a whole run, carrying the phase (pc-inflate,           ; Z1's S2, piece 2)

    The related pairs are [RXQ]: [RelH] (before CHECK's accounting) or [RelHC] with the mode past CHECK ([QHC]).
    - [relH_run_nc]: from a [RelH] pair not at CHECK, a trip that runs gives a [Rel2] pair ([RelH] after the MATCH
      stutter), never a [RelHC] one;
    - [run_post_bad]: from CHECK, LENGTH, DONE, BAD, MEM or SYNC, a trip that runs ends at BAD;
    so the phase is kept, and [track_end3] chains the trips as [UB.R2W.ZTrack.track_end] does. *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistWG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistYG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistLX.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistLM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistCL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistLL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistDisp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTrack.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistE.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistTG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistHC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistCK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistHD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZMatchM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistRM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistUM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistRGM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistTGM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZWinD.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

(** ** A [RelH] trip away from CHECK stays [RelH] (up to the stutter) *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition DOutR (fl a b : Z) (m : AM unit) (y u : iw) : Prop :=
  forall y1, m y = ARun tt y1 -> exists u1, m u = ARun tt u1 /\ Rel2 fl a b y1 u1.

Lemma DOutR_LockH : forall (P : Z -> Z -> iw -> Prop) fl (m : AM unit) a b y u, LockH P m -> RelH a b y u -> P a b y ->
  DOutR fl a b m y u.
Proof.
  intros P fl m a b y u H R Py y1 E. destruct (H a b y u R Py) as (H1 & _ & _).
  destruct (H1 tt y1 E) as (u1 & Eu & R1). exists u1. split; [exact Eu | apply Rel2_of, R1].
Qed.

Lemma DOutR_LockR : forall Q fl (m : AM unit) a b y u, LockR Q fl m -> RelH a b y u -> Q a b y u -> DOutR fl a b m y u.
Proof.
  intros Q fl m a b y u H R Qy y1 E. destruct (H a b y u R Qy) as (H1 & _ & _). exact (H1 y1 E).
Qed.

Lemma DOutR_LockRD : forall D Q fl (m : AM unit) a b y u, LockRD D Q fl m -> RelH a b y u -> Q a b y u ->
  RestOK D m u -> DOutR fl a b m y u.
Proof. intros D Q fl m a b y u H R Qy Ro. exact (DOutR_LockR _ fl m a b y u H R (conj Qy Ro)). Qed.

Theorem relH_run_nc : forall D fl a b y u, RelH a b y u -> QH D a b y u ->
  (is_mode (w_s u) <> LIT -> RestOK D (dispatch ivar_slow fl) u) -> is_mode (w_s y) <> CHECK ->
  DOutR fl a b (dispatch ivar_slow fl) y u.
Proof.
  intros D fl a b y u R Q Hrd0 NC.
  assert (Em : is_mode (w_s y) = is_mode (w_s u)) by (rewrite (rh_s _ _ _ _ R); reflexivity).
  destruct Q as (QHd & QEx & (QD1 & QD2) & QCp & QTb & QLl & QCl & QL_ & QLn & QLe & QDi & QDx & QMa & QCk & QLg).
  rewrite Em in QHd, QEx, QD1, QD2, QCp, QTb, QLl, QCl, QL_, QLn, QLe, QDi, QDx, QMa, QCk, QLg, NC.
  unfold RestOK in Hrd0. cbv [dispatch abind gs] in Hrd0. cbv beta in Hrd0. revert Hrd0.
  unfold DOutR. cbv [dispatch abind gs]. rewrite Em.
  destruct (Z.eqb_spec (is_mode (w_s u)) HEAD) as [M|M].
  { intros _. exact (DOutR_LockH B0 fl _ a b y u (LockH_HEAD0 ivar_slow) R (QHd ltac:(tauto))). }
  destruct (Z.eqb_spec (is_mode (w_s u)) FLAGS) as [M1|M1].
  { intros _. exact (DOutR_LockH B0 fl _ a b y u LockH_FLAGS0 R (QHd ltac:(tauto))). }
  destruct (Z.eqb_spec (is_mode (w_s u)) TIME) as [M2|M2].
  { intros _. exact (DOutR_LockH B0 fl _ a b y u LockH_TIME0 R (QHd ltac:(tauto))). }
  destruct (Z.eqb_spec (is_mode (w_s u)) OS) as [M3|M3].
  { intros _. exact (DOutR_LockH B0 fl _ a b y u LockH_OS0 R (QHd ltac:(tauto))). }
  destruct (Z.eqb_spec (is_mode (w_s u)) EXLEN) as [M4|M4].
  { intros _. exact (DOutR_LockH B0 fl _ a b y u LockH_EXLEN0 R (QHd ltac:(tauto))). }
  destruct (Z.eqb_spec (is_mode (w_s u)) EXTRA) as [M5|M5].
  { intros _. exact (DOutR_LockH PE fl _ a b y u LockH_EXTRA0 R (QEx M5)). }
  destruct (Z.eqb_spec (is_mode (w_s u)) NAME) as [M6|M6].
  { intros _. exact (DOutR_LockH B0 fl _ a b y u LockH_NAME0 R (QHd ltac:(tauto))). }
  destruct (Z.eqb_spec (is_mode (w_s u)) COMMENT) as [M7|M7].
  { intros _. exact (DOutR_LockH B0 fl _ a b y u LockH_COMMENT0 R (QHd ltac:(tauto))). }
  destruct (Z.eqb_spec (is_mode (w_s u)) HCRC) as [M8|M8].
  { intros _. exact (DOutR_LockH B0 fl _ a b y u LockH_HCRC0 R (QHd ltac:(tauto))). }
  destruct (Z.eqb_spec (is_mode (w_s u)) DICTID) as [M9|M9]; [contradiction|].
  destruct (Z.eqb_spec (is_mode (w_s u)) DICT) as [M10|M10]; [contradiction|].
  destruct (Z.eqb_spec (is_mode (w_s u)) TYPE) as [M11|M11].
  { intros _. exact (DOutR_LockH T3 fl _ a b y u (LockH_TYPE ivar_slow fl) R I). }
  destruct (Z.eqb_spec (is_mode (w_s u)) TYPEDO) as [M12|M12].
  { intros _. exact (DOutR_LockH T3 fl _ a b y u (LockH_TYPEDO ivar_slow fl) R I). }
  destruct (Z.eqb_spec (is_mode (w_s u)) STORED) as [M13|M13].
  { intros _. exact (DOutR_LockH T3 fl _ a b y u (LockH_STORED ivar_slow fl) R I). }
  destruct (Z.eqb_spec (is_mode (w_s u)) COPY_) as [M14|M14].
  { intros _. exact (DOutR_LockH (QL LenNN) fl _ a b y u LockH_COPY_ R (QCp (or_introl M14))). }
  destruct (Z.eqb_spec (is_mode (w_s u)) COPY) as [M15|M15].
  { intros _. exact (DOutR_LockH (fun _ _ y => 0 <= is_length (w_s y)) fl _ a b y u LockH_COPY R (QCp (or_intror M15))). }
  destruct (Z.eqb_spec (is_mode (w_s u)) TABLE) as [M16|M16].
  { intros Hrd. assert (Hr : RestOK D (arm_TABLE ivar_slow fl) u)
      by (intros u' Hu'; exact (Hrd ltac:(nlit M16) u' Hu')).
    exact (DOutR_LockRD D (QTB D) fl _ a b y u (LockR_TABLE_g D fl) R (QTb M16) Hr). }
  destruct (Z.eqb_spec (is_mode (w_s u)) LENLENS) as [M17|M17].
  { intros Hrd. assert (Hr : RestOK D (arm_LENLENS ivar_slow fl) u)
      by (intros u' Hu'; exact (Hrd ltac:(nlit M17) u' Hu')).
    exact (DOutR_LockRD D (QLL D) fl _ a b y u (LockR_LENLENS_g D fl) R (QLl M17) Hr). }
  destruct (Z.eqb_spec (is_mode (w_s u)) CODELENS) as [M18|M18].
  { intros Hrd. assert (Hr : RestOK D (arm_CODELENS ivar_slow fl) u)
      by (intros u' Hu'; exact (Hrd ltac:(nlit M18) u' Hu')).
    exact (DOutR_LockRD D (QCL D) fl _ a b y u (LockR_CODELENS_g D fl) R (QCl M18) Hr). }
  destruct (Z.eqb_spec (is_mode (w_s u)) LEN_) as [M19|M19].
  { intros Hrd. assert (Hr : RestOK D (arm_LEN_ ivar_slow) u)
      by (intros u' Hu'; exact (Hrd ltac:(nlit M19) u' Hu')).
    exact (DOutR_LockRD D (QLEN_ D) fl _ a b y u (LockR_LEN__g D fl) R (QL_ M19) Hr). }
  destruct (Z.eqb_spec (is_mode (w_s u)) LEN) as [M20|M20].
  { intros Hrd. assert (Hr : RestOK D (arm_LEN ivar_slow) u)
      by (intros u' Hu'; exact (Hrd ltac:(nlit M20) u' Hu')).
    exact (DOutR_LockRD D (QLENG D) fl _ a b y u (LockR_LEN_s_g D fl) R (QLn M20) Hr). }
  destruct (Z.eqb_spec (is_mode (w_s u)) LENEXT) as [M21|M21].
  { intros Hrd. assert (Hr : RestOK D (arm_LENEXT ivar_slow) u)
      by (intros u' Hu'; exact (Hrd ltac:(nlit M21) u' Hu')).
    exact (DOutR_LockRD D (QLENEXTG D) fl _ a b y u (LockR_LENEXT_g D fl) R (QLe M21) Hr). }
  destruct (Z.eqb_spec (is_mode (w_s u)) DIST) as [M22|M22].
  { intros Hrd. assert (Hr : RestOK D (arm_DIST ivar_slow) u)
      by (intros u' Hu'; exact (Hrd ltac:(nlit M22) u' Hu')).
    exact (DOutR_LockRD D (QDISTG D) fl _ a b y u (LockR_DIST_g D fl) R (QDi M22) Hr). }
  destruct (Z.eqb_spec (is_mode (w_s u)) DISTEXT) as [M23|M23].
  { intros Hrd. assert (Hr : RestOK D (arm_DISTEXT ivar_slow) u)
      by (intros u' Hu'; exact (Hrd ltac:(nlit M23) u' Hu')).
    exact (DOutR_LockRD D (QDXG D) fl _ a b y u (LockR_DISTEXT_g D fl) R (QDx M23) Hr). }
  destruct (Z.eqb_spec (is_mode (w_s u)) MATCH) as [M24|M24].
  { intros _. exact (DOutR_LockR GOk fl _ a b y u (LockR_MATCH_g fl) R (QMa M24)). }
  destruct (Z.eqb_spec (is_mode (w_s u)) LIT) as [M25|M25].
  { intros _. exact (DOutR_LockH T3 fl _ a b y u LockH_LIT R I). }
  destruct (Z.eqb_spec (is_mode (w_s u)) CHECK) as [M26|M26]; [contradiction|].
  destruct (Z.eqb_spec (is_mode (w_s u)) LENGTH) as [M27|M27]; [contradiction|].
  destruct (Z.eqb_spec (is_mode (w_s u)) DONE) as [M28|M28].
  { intros _. exact (DOutR_LockH T3 fl _ a b y u LockH_DONE R I). }
  destruct (Z.eqb_spec (is_mode (w_s u)) BAD) as [M29|M29].
  { intros _. exact (DOutR_LockH T3 fl _ a b y u LockH_BAD R I). }
  destruct (Z.eqb_spec (is_mode (w_s u)) MEM) as [M30|M30].
  { intros _. exact (DOutR_LockH T3 fl _ a b y u LockH_MEM R I). }
  intros _. exact (DOutR_LockH T3 fl _ a b y u LockH_SYNC R I).
Qed.

(** ** Past CHECK, a trip that runs ends at BAD *)

Definition RB (m : AM bool) : Prop := forall w w1, m w = ARun false w1 -> is_mode (w_s w1) = BAD.

Lemma RB_bind : forall {A} (m : AM A) (f : A -> AM bool), (forall x, RB (f x)) -> RB (abind m f).
Proof.
  intros A m f H w w1 E. rewrite abind_run in E. destruct (m w) as [x w2 | w2 | rc w2]; try discriminate E.
  exact (H x w2 w1 E).
Qed.
Lemma RB_if : forall (c : bool) (m1 m2 : AM bool), RB m1 -> RB m2 -> RB (if c then m1 else m2).
Proof. intros c m1 m2 H1 H2. destruct c; assumption. Qed.
Lemma RB_true : RB (aret true). Proof. intros w w1 E. discriminate E. Qed.
Lemma RB_bad : forall msg, RB (go_bad msg ;; aret false).
Proof. intros msg w w1 E. cbv [go_bad set_msg set_mode abind uc us aret] in E. injection E as <-. reflexivity. Qed.

End RtBudS.
Ltac rb := repeat first
  [ apply RB_true | apply RB_bad | apply RB_if
  | match goal with |- RB (let _ := _ in _) => cbv zeta end
  | apply RB_bind; intros ? ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma bind_run : forall {A B} (m : AM A) (f : A -> AM B) w x w1, abind m f w = ARun x w1 ->
  exists y w2, m w = ARun y w2 /\ f y w2 = ARun x w1.
Proof.
  intros A B m f w x w1 E. rewrite abind_run in E. destruct (m w) as [y w2 | w2 | rc w2]; try discriminate E.
  exists y, w2. split; [reflexivity | exact E].
Qed.

Lemma run_LENGTH_bad : forall w w1, arm_LENGTH w = ARun tt w1 -> is_mode (w_s w1) = BAD.
Proof.
  intros w w1 E. unfold arm_LENGTH in E. rewrite gs_bind in E. cbv beta in E.
  destruct (bind_run _ _ _ _ _ E) as ([] & w2 & E1 & E2).
  - exfalso. cbv [set_mode abind us arm_DONE ur aleave] in E2. discriminate E2.
  - cbv beta iota in E2. unfold aret in E2. injection E2 as <-.
    assert (H : RB (if negb (is_wrap (w_s w) =? 0) && negb (is_flags (w_s w) =? 0) then
                NEEDBITS 32 ;;
                do hold <- HOLD ;
                do s <- gs (fun s => s) ;
                if negb (Z.land (is_wrap s) 4 =? 0) && negb (hold =? Z.land (is_total s) 4294967295)
                then go_bad MSG_incorrect_length_check ;; aret false
                else INITBITS ;; aret true
              else aret true)) by rb.
    exact (H w w2 E1).
Qed.

Lemma run_CHECK_bad : forall w w1, arm_CHECK w = ARun tt w1 -> is_mode (w_s w1) = BAD.
Proof.
  intros w w1 E. unfold arm_CHECK in E. rewrite gs_bind in E. cbv beta in E.
  destruct (bind_run _ _ _ _ _ E) as ([] & w2 & E1 & E2).
  - cbv beta iota in E2. destruct (bind_run _ _ _ _ _ E2) as ([] & w3 & E3 & E4).
    exact (run_LENGTH_bad w3 w1 E4).
  - cbv beta iota in E2. unfold aret in E2. injection E2 as <-.
    match type of E1 with ?m w = _ => assert (H : RB m) by rb end.
    exact (H w w2 E1).
Qed.

Lemma run_post_bad : forall fl w w1,
  is_mode (w_s w) = CHECK \/ is_mode (w_s w) = LENGTH \/ is_mode (w_s w) = DONE \/ is_mode (w_s w) = BAD
  \/ is_mode (w_s w) = MEM \/ is_mode (w_s w) = SYNC ->
  dispatch ivar_slow fl w = ARun tt w1 -> is_mode (w_s w1) = BAD.
Proof.
  intros fl w w1 HM E. rewrite (ZDisp.dispatch_sel fl w) in E.
  destruct HM as [M | [M | [M | [M | [M | M]]]]]; rewrite M in E.
  - change (ZDisp.sel fl CHECK) with arm_CHECK in E. exact (run_CHECK_bad w w1 E).
  - change (ZDisp.sel fl LENGTH) with arm_LENGTH in E. exact (run_LENGTH_bad w w1 E).
  - change (ZDisp.sel fl DONE) with arm_DONE in E. cbv [arm_DONE abind ur aleave] in E. discriminate E.
  - change (ZDisp.sel fl BAD) with arm_BAD in E. cbv [arm_BAD abind ur aleave] in E. discriminate E.
  - change (ZDisp.sel fl MEM) with arm_MEM in E. cbv [arm_MEM areturn] in E. discriminate E.
  - change (ZDisp.sel fl SYNC) with arm_SYNC in E. cbv [arm_SYNC areturn] in E. discriminate E.
Qed.

(** ** The trips chained, with the phase *)

Definition RXQ (a b : Z) (y u : iw) : Prop := RelH a b y u \/ (RelHC a b y u /\ QHC y).

Section Track3.
  Variables (D fl a b : Z) (y0 u0 : iw).
  Hypothesis HQ : forall y u, Steps ivar_slow fl y0 y -> Steps ivar_slow fl u0 u -> RelH a b y u ->
    is_mode (w_s y) <> LENGTH -> QH D a b y u.
  Hypothesis HCV : forall y u, Steps ivar_slow fl y0 y -> Steps ivar_slow fl u0 u -> RelH a b y u ->
    is_mode (w_s y) = LENGTH -> RelHC a b y u.
  Hypothesis HF : FutOK D fl u0.

  (** One trip from a related pair: the end is related, or the next pair is. *)
  Lemma step3 : forall y u, Steps ivar_slow fl y0 y -> Steps ivar_slow fl u0 u -> RXQ a b y u ->
    (forall yf, dispatch ivar_slow fl y = ALeave yf -> exists uf, dispatch ivar_slow fl u = ALeave uf /\ UB.R2.ZHistCK.RX a b yf uf)
    /\ (forall rc yf, dispatch ivar_slow fl y = ARet rc yf -> exists uf, dispatch ivar_slow fl u = ARet rc uf /\ UB.R2.ZHistCK.RX a b yf uf)
    /\ (forall y1, dispatch ivar_slow fl y = ARun tt y1 -> exists u1, dispatch ivar_slow fl u = ARun tt u1 /\
          ((exists ys us, MSteps ivar_slow fl y1 ys /\ MSteps ivar_slow fl u1 us /\ RelH a b ys us)
           \/ (RelHC a b y1 u1 /\ QHC y1))).
  Proof.
    intros y u Hy Hu R.
    destruct R as [R | (Rc & Qc)].
    - destruct (Z.eq_dec (is_mode (w_s y)) LENGTH) as [L | L].
      + (* at LENGTH: switch to RelHC *)
        pose proof (HCV y u Hy Hu R L) as Rc.
        assert (Qc : QHC y) by (unfold QHC; left; exact L).
        destruct (dispatch_relHC fl a b y u Rc Qc) as (D1 & D2 & D3).
        split; [exact D3|]. split; [exact D2|].
        intros y1 E. destruct (D1 y1 E) as (u1 & Eu & [R2 | R2]); exists u1; split; try exact Eu.
        * left. exact R2.
        * right. split; [exact R2|]. unfold QHC. right; right; left.
          apply (run_post_bad fl y y1); [right; left; exact L | exact E].
      + pose proof (HQ y u Hy Hu R L) as Qh.
        destruct (dispatch_relH D fl a b y u R Qh (proj2 (HF u Hu))) as (D1 & D2 & D3).
        split; [exact D3|]. split; [exact D2|].
        intros y1 E. destruct (Z.eq_dec (is_mode (w_s y)) CHECK) as [C | C].
        * destruct (D1 y1 E) as (u1 & Eu & [R2 | R2]); exists u1; split; try exact Eu.
          -- left. exact R2.
          -- right. split; [exact R2|]. unfold QHC. right; right; left.
             apply (run_post_bad fl y y1); [left; exact C | exact E].
        * destruct (relH_run_nc D fl a b y u R Qh (proj2 (HF u Hu)) C y1 E) as (u1 & Eu & R2).
          exists u1. split; [exact Eu | left; exact R2].
    - destruct (dispatch_relHC fl a b y u Rc Qc) as (D1 & D2 & D3).
      split; [exact D3|]. split; [exact D2|].
      intros y1 E. destruct (D1 y1 E) as (u1 & Eu & [R2 | R2]); exists u1; split; try exact Eu.
      + left. exact R2.
      + right. split; [exact R2|]. unfold QHC. right; right; left.
        apply (run_post_bad fl y y1); [| exact E].
        unfold QHC in Qc. destruct Qc as [Q | [Q | [Q | [Q | Q]]]]; tauto.
  Qed.

  Theorem track_end3 : forall n y u ym, Steps ivar_slow fl y0 y -> Steps ivar_slow fl u0 u -> RXQ a b y u ->
    StepsN ivar_slow fl n y ym ->
    (forall yf, dispatch ivar_slow fl ym = ALeave yf ->
       exists um uf, Steps ivar_slow fl u um /\ dispatch ivar_slow fl um = ALeave uf /\ UB.R2.ZHistCK.RX a b yf uf)
    /\ (forall rc yf, dispatch ivar_slow fl ym = ARet rc yf ->
       exists um uf, Steps ivar_slow fl u um /\ dispatch ivar_slow fl um = ARet rc uf /\ UB.R2.ZHistCK.RX a b yf uf).
  Proof.
    induction n as [n IH] using lt_wf_ind. intros y u ym Hy Hu R SN.
    destruct (step3 y u Hy Hu R) as (D3 & D2 & D1).
    inversion SN as [w Hw1 Hw2 | n' w y1 v Ed SN' Hn Hw Hv]; subst.
    - split.
      + intros yf E. destruct (D3 yf E) as (uf & Eu & R'). exists u, uf. split; [apply St_refl | split; assumption].
      + intros rc yf E. destruct (D2 rc yf E) as (uf & Eu & R'). exists u, uf.
        split; [apply St_refl | split; assumption].
    - destruct (D1 y1 Ed) as (u1 & Eu1 & [(ys & us & MSy & MSu & Rs) | Rc]).
      all: try (pose proof (MSteps_Steps _ _ _ _ MSy) as Sy; pose proof (MSteps_Steps _ _ _ _ MSu) as Su).
      + assert (Hys : Steps ivar_slow fl y0 ys) by exact (Steps_trans _ _ _ _ _ Hy (St_step _ _ _ _ _ Ed Sy)).
        assert (Hus : Steps ivar_slow fl u0 us) by exact (Steps_trans _ _ _ _ _ Hu (St_step _ _ _ _ _ Eu1 Su)).
        split.
        * intros yf E.
          destruct (before_end _ _ _ _ Sy n' ym SN' ltac:(intros x; rewrite E; discriminate)) as (m & Hm & SNm).
          destruct (IH m ltac:(lia) ys us ym Hys Hus (or_introl Rs) SNm) as (IHl & _).
          destruct (IHl yf E) as (um & uf & Sum & Eum & R').
          exists um, uf. split; [exact (St_step _ _ _ _ _ Eu1 (Steps_trans _ _ _ _ _ Su Sum)) | split; assumption].
        * intros rc yf E.
          destruct (before_end _ _ _ _ Sy n' ym SN' ltac:(intros x; rewrite E; discriminate)) as (m & Hm & SNm).
          destruct (IH m ltac:(lia) ys us ym Hys Hus (or_introl Rs) SNm) as (_ & IHr).
          destruct (IHr rc yf E) as (um & uf & Sum & Eum & R').
          exists um, uf. split; [exact (St_step _ _ _ _ _ Eu1 (Steps_trans _ _ _ _ _ Su Sum)) | split; assumption].
      + assert (Hy1 : Steps ivar_slow fl y0 y1) by exact (Steps_trans _ _ _ _ _ Hy (Steps_one _ _ _ _ Ed)).
        assert (Hu1 : Steps ivar_slow fl u0 u1) by exact (Steps_trans _ _ _ _ _ Hu (Steps_one _ _ _ _ Eu1)).
        destruct (IH n' ltac:(lia) y1 u1 ym Hy1 Hu1 (or_intror Rc) SN') as (IHl & IHr).
        split.
        * intros yf E. destruct (IHl yf E) as (um & uf & Sum & Eum & R').
          exists um, uf. split; [exact (St_step _ _ _ _ _ Eu1 Sum) | split; assumption].
        * intros rc yf E. destruct (IHr rc yf E) as (um & uf & Sum & Eum & R').
          exists um, uf. split; [exact (St_step _ _ _ _ _ Eu1 Sum) | split; assumption].
  Qed.
End Track3.

End RtBudS.
