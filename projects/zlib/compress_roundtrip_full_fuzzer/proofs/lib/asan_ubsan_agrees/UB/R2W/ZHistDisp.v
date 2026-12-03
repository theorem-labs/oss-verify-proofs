(* U twin of                 (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* R2W twin of                (md5                                 ), pc-inflate           , I4a; module paths only *)
(** * R2.ZHistDisp — layer 2 at the dispatch level (pc-inflate,           ; Z1's S2)

    One dispatch of the slow machine, on the run with the history in its window ([y]) and on the run with the
    history in its output buffer ([u]):
    - before CHECK's accounting ([RelH], with the per-mode facts [QH]) a trip is matched up to a stutter
      ([Rel2]) or, at CHECK, ends after the accounting ([RelHC]);
    - after it ([RelHC], modes LENGTH / DONE / BAD / MEM / SYNC) the trips are in lockstep.
    A leave or a return keeps [RX] (= [RelH] or [RelHC]). *)

From Stdlib Require Import ZArith List Bool Lia.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZMatchM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistRM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistUM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistRGM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistTGM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZWinD.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition DOut (fl a b : Z) (m : AM unit) (y u : iw) : Prop :=
  (forall y1, m y = ARun tt y1 -> exists u1, m u = ARun tt u1 /\ (Rel2 fl a b y1 u1 \/ RelHC a b y1 u1))
  /\ (forall rc y1, m y = ARet rc y1 -> exists u1, m u = ARet rc u1 /\ RX a b y1 u1)
  /\ (forall y1, m y = ALeave y1 -> exists u1, m u = ALeave u1 /\ RX a b y1 u1).

Lemma DOut_LockR : forall Q fl (m : AM unit) a b y u, LockR Q fl m -> RelH a b y u -> Q a b y u -> DOut fl a b m y u.
Proof.
  intros Q fl m a b y u H R Qy. destruct (H a b y u R Qy) as (H1 & H2 & H3). split; [|split].
  - intros y1 E. destruct (H1 y1 E) as (u1 & Eu & R1). exists u1. split; [exact Eu | left; exact R1].
  - intros rc y1 E. destruct (H2 rc y1 E) as (u1 & Eu & R1). exists u1. split; [exact Eu | left; exact R1].
  - intros y1 E. destruct (H3 y1 E) as (u1 & Eu & R1). exists u1. split; [exact Eu | left; exact R1].
Qed.

Lemma DOut_LockRD : forall D Q fl (m : AM unit) a b y u, LockRD D Q fl m -> RelH a b y u -> Q a b y u ->
  RestOK D m u -> DOut fl a b m y u.
Proof. intros D Q fl m a b y u H R Qy Ro. exact (DOut_LockR _ fl m a b y u H R (conj Qy Ro)). Qed.

Lemma DOut_LockH : forall (P : Z -> Z -> iw -> Prop) fl (m : AM unit) a b y u, LockH P m -> RelH a b y u -> P a b y ->
  DOut fl a b m y u.
Proof.
  intros P fl m a b y u H R Py. destruct (H a b y u R Py) as (H1 & H2 & H3). split; [|split].
  - intros y1 E. destruct (H1 tt y1 E) as (u1 & Eu & R1). exists u1. split; [exact Eu | left; apply Rel2_of, R1].
  - intros rc y1 E. destruct (H2 rc y1 E) as (u1 & Eu & R1). exists u1. split; [exact Eu | left; exact R1].
  - intros y1 E. destruct (H3 y1 E) as (u1 & Eu & R1). exists u1. split; [exact Eu | left; exact R1].
Qed.

Lemma DOut_LockHC : forall fl (m : AM unit) a b y u, LockHC T3 m -> RelHC a b y u -> DOut fl a b m y u.
Proof.
  intros fl m a b y u H R. destruct (H a b y u R I) as (H1 & H2 & H3). split; [|split].
  - intros y1 E. destruct (H1 tt y1 E) as (u1 & Eu & R1). exists u1. split; [exact Eu | right; exact R1].
  - intros rc y1 E. destruct (H2 rc y1 E) as (u1 & Eu & R1). exists u1. split; [exact Eu | right; exact R1].
  - intros y1 E. destruct (H3 y1 E) as (u1 & Eu & R1). exists u1. split; [exact Eu | right; exact R1].
Qed.

Lemma DOut_CHECK : forall fl a b y u, RelH a b y u -> PCK a b y u -> DOut fl a b arm_CHECK y u.
Proof.
  intros fl a b y u R P. destruct (LockX_CHECK a b y u R P) as (H1 & H2 & H3). split; [|split].
  - intros y1 E. destruct (H1 y1 E) as (u1 & Eu & [R1 | R1]); exists u1; split; try exact Eu.
    + left. apply Rel2_of, R1.
    + right. exact R1.
  - exact H2.
  - exact H3.
Qed.

(** LEN_ on its own. *)
Definition QLEN_ (D a b : Z) (y u : iw) : Prop :=
  is_mode (w_s y) = LEN_
  /\ (exists ext, tab_ok LENS (fun i => cat (is_codes (w_s y)) (is_lencode (w_s y)) i) (is_lenbits (w_s y)) ext = true)
  /\ (exists ext, tab_ok DISTS (fun i => cat (is_codes (w_s y)) (is_distcode (w_s y)) i) (is_distbits (w_s y)) ext
                 = true)
  /\ RoomG D a b y u.

Lemma LockR_LEN__g : forall D fl, LockRD D (QLEN_ D) fl (arm_LEN_ ivar_slow).
Proof.
  intros D fl. unfold arm_LEN_. apply (LockRD_bind D _ (fun _ => QLENG D)).
  { apply LockH_set_mode. }
  { intros a b y u x y' u' (_ & TL & TD & Rm) R Ey Eu R'. unfold set_mode, us in Ey, Eu.
    injection Ey as _ <-. injection Eu as _ <-. apply QLENG_of; [reflexivity | exact TL | exact TD | exact Rm]. }
  intros _. apply LockR_LEN_s_g.
Qed.

(** The per-mode facts before CHECK's accounting. *)
Definition QH (D a b : Z) (y u : iw) : Prop :=
  let m := is_mode (w_s y) in
  (m = HEAD \/ m = FLAGS \/ m = TIME \/ m = OS \/ m = EXLEN \/ m = NAME \/ m = COMMENT \/ m = HCRC -> b = 0)
  /\ (m = EXTRA -> PE a b y)
  /\ (m <> DICTID /\ m <> DICT)
  /\ (m = COPY_ \/ m = COPY -> 0 <= is_length (w_s y))
  /\ (m = TABLE -> QTB D a b y u)
  /\ (m = LENLENS -> QLL D a b y u)
  /\ (m = CODELENS -> QCL D a b y u)
  /\ (m = LEN_ -> QLEN_ D a b y u)
  /\ (m = LEN -> QLENG D a b y u)
  /\ (m = LENEXT -> QLENEXTG D a b y u)
  /\ (m = DIST -> QDISTG D a b y u)
  /\ (m = DISTEXT -> QDXG D a b y u)
  /\ (m = MATCH -> GOk a b y u)
  /\ (m = CHECK -> PCK a b y u)
  /\ m <> LENGTH.

End RtBudS.
Ltac nlit M := rewrite M; cbv; discriminate.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Theorem dispatch_relH : forall D fl a b y u, RelH a b y u -> QH D a b y u ->
  (is_mode (w_s u) <> LIT -> RestOK D (dispatch ivar_slow fl) u) -> DOut fl a b (dispatch ivar_slow fl) y u.
Proof.
  intros D fl a b y u R Q Hrd0.
  assert (Em : is_mode (w_s y) = is_mode (w_s u)) by (rewrite (rh_s _ _ _ _ R); reflexivity).
  destruct Q as (QHd & QEx & (QD1 & QD2) & QCp & QTb & QLl & QCl & QL_ & QLn & QLe & QDi & QDx & QMa & QCk & QLg).
  rewrite Em in QHd, QEx, QD1, QD2, QCp, QTb, QLl, QCl, QL_, QLn, QLe, QDi, QDx, QMa, QCk, QLg.
  unfold RestOK in Hrd0. cbv [dispatch abind gs] in Hrd0. cbv beta in Hrd0. revert Hrd0.
  unfold DOut. cbv [dispatch abind gs]. rewrite Em.
  destruct (Z.eqb_spec (is_mode (w_s u)) HEAD) as [M|M].
  { intros _. exact (DOut_LockH B0 fl _ a b y u (LockH_HEAD0 ivar_slow) R (QHd ltac:(tauto))). }
  destruct (Z.eqb_spec (is_mode (w_s u)) FLAGS) as [M1|M1].
  { intros _. exact (DOut_LockH B0 fl _ a b y u LockH_FLAGS0 R (QHd ltac:(tauto))). }
  destruct (Z.eqb_spec (is_mode (w_s u)) TIME) as [M2|M2].
  { intros _. exact (DOut_LockH B0 fl _ a b y u LockH_TIME0 R (QHd ltac:(tauto))). }
  destruct (Z.eqb_spec (is_mode (w_s u)) OS) as [M3|M3].
  { intros _. exact (DOut_LockH B0 fl _ a b y u LockH_OS0 R (QHd ltac:(tauto))). }
  destruct (Z.eqb_spec (is_mode (w_s u)) EXLEN) as [M4|M4].
  { intros _. exact (DOut_LockH B0 fl _ a b y u LockH_EXLEN0 R (QHd ltac:(tauto))). }
  destruct (Z.eqb_spec (is_mode (w_s u)) EXTRA) as [M5|M5].
  { intros _. exact (DOut_LockH PE fl _ a b y u LockH_EXTRA0 R (QEx M5)). }
  destruct (Z.eqb_spec (is_mode (w_s u)) NAME) as [M6|M6].
  { intros _. exact (DOut_LockH B0 fl _ a b y u LockH_NAME0 R (QHd ltac:(tauto))). }
  destruct (Z.eqb_spec (is_mode (w_s u)) COMMENT) as [M7|M7].
  { intros _. exact (DOut_LockH B0 fl _ a b y u LockH_COMMENT0 R (QHd ltac:(tauto))). }
  destruct (Z.eqb_spec (is_mode (w_s u)) HCRC) as [M8|M8].
  { intros _. exact (DOut_LockH B0 fl _ a b y u LockH_HCRC0 R (QHd ltac:(tauto))). }
  destruct (Z.eqb_spec (is_mode (w_s u)) DICTID) as [M9|M9]; [contradiction|].
  destruct (Z.eqb_spec (is_mode (w_s u)) DICT) as [M10|M10]; [contradiction|].
  destruct (Z.eqb_spec (is_mode (w_s u)) TYPE) as [M11|M11].
  { intros _. exact (DOut_LockH T3 fl _ a b y u (LockH_TYPE ivar_slow fl) R I). }
  destruct (Z.eqb_spec (is_mode (w_s u)) TYPEDO) as [M12|M12].
  { intros _. exact (DOut_LockH T3 fl _ a b y u (LockH_TYPEDO ivar_slow fl) R I). }
  destruct (Z.eqb_spec (is_mode (w_s u)) STORED) as [M13|M13].
  { intros _. exact (DOut_LockH T3 fl _ a b y u (LockH_STORED ivar_slow fl) R I). }
  destruct (Z.eqb_spec (is_mode (w_s u)) COPY_) as [M14|M14].
  { intros _. exact (DOut_LockH (QL LenNN) fl _ a b y u LockH_COPY_ R (QCp (or_introl M14))). }
  destruct (Z.eqb_spec (is_mode (w_s u)) COPY) as [M15|M15].
  { intros _. exact (DOut_LockH (fun _ _ y => 0 <= is_length (w_s y)) fl _ a b y u LockH_COPY R (QCp (or_intror M15))). }
  destruct (Z.eqb_spec (is_mode (w_s u)) TABLE) as [M16|M16].
  { intros Hrd. assert (Hr : RestOK D (arm_TABLE ivar_slow fl) u)
      by (intros u' Hu'; exact (Hrd ltac:(nlit M16) u' Hu')).
    exact (DOut_LockRD D (QTB D) fl _ a b y u (LockR_TABLE_g D fl) R (QTb M16) Hr). }
  destruct (Z.eqb_spec (is_mode (w_s u)) LENLENS) as [M17|M17].
  { intros Hrd. assert (Hr : RestOK D (arm_LENLENS ivar_slow fl) u)
      by (intros u' Hu'; exact (Hrd ltac:(nlit M17) u' Hu')).
    exact (DOut_LockRD D (QLL D) fl _ a b y u (LockR_LENLENS_g D fl) R (QLl M17) Hr). }
  destruct (Z.eqb_spec (is_mode (w_s u)) CODELENS) as [M18|M18].
  { intros Hrd. assert (Hr : RestOK D (arm_CODELENS ivar_slow fl) u)
      by (intros u' Hu'; exact (Hrd ltac:(nlit M18) u' Hu')).
    exact (DOut_LockRD D (QCL D) fl _ a b y u (LockR_CODELENS_g D fl) R (QCl M18) Hr). }
  destruct (Z.eqb_spec (is_mode (w_s u)) LEN_) as [M19|M19].
  { intros Hrd. assert (Hr : RestOK D (arm_LEN_ ivar_slow) u)
      by (intros u' Hu'; exact (Hrd ltac:(nlit M19) u' Hu')).
    exact (DOut_LockRD D (QLEN_ D) fl _ a b y u (LockR_LEN__g D fl) R (QL_ M19) Hr). }
  destruct (Z.eqb_spec (is_mode (w_s u)) LEN) as [M20|M20].
  { intros Hrd. assert (Hr : RestOK D (arm_LEN ivar_slow) u)
      by (intros u' Hu'; exact (Hrd ltac:(nlit M20) u' Hu')).
    exact (DOut_LockRD D (QLENG D) fl _ a b y u (LockR_LEN_s_g D fl) R (QLn M20) Hr). }
  destruct (Z.eqb_spec (is_mode (w_s u)) LENEXT) as [M21|M21].
  { intros Hrd. assert (Hr : RestOK D (arm_LENEXT ivar_slow) u)
      by (intros u' Hu'; exact (Hrd ltac:(nlit M21) u' Hu')).
    exact (DOut_LockRD D (QLENEXTG D) fl _ a b y u (LockR_LENEXT_g D fl) R (QLe M21) Hr). }
  destruct (Z.eqb_spec (is_mode (w_s u)) DIST) as [M22|M22].
  { intros Hrd. assert (Hr : RestOK D (arm_DIST ivar_slow) u)
      by (intros u' Hu'; exact (Hrd ltac:(nlit M22) u' Hu')).
    exact (DOut_LockRD D (QDISTG D) fl _ a b y u (LockR_DIST_g D fl) R (QDi M22) Hr). }
  destruct (Z.eqb_spec (is_mode (w_s u)) DISTEXT) as [M23|M23].
  { intros Hrd. assert (Hr : RestOK D (arm_DISTEXT ivar_slow) u)
      by (intros u' Hu'; exact (Hrd ltac:(nlit M23) u' Hu')).
    exact (DOut_LockRD D (QDXG D) fl _ a b y u (LockR_DISTEXT_g D fl) R (QDx M23) Hr). }
  destruct (Z.eqb_spec (is_mode (w_s u)) MATCH) as [M24|M24].
  { intros _. exact (DOut_LockR GOk fl _ a b y u (LockR_MATCH_g fl) R (QMa M24)). }
  destruct (Z.eqb_spec (is_mode (w_s u)) LIT) as [M25|M25].
  { intros _. exact (DOut_LockH T3 fl _ a b y u LockH_LIT R I). }
  destruct (Z.eqb_spec (is_mode (w_s u)) CHECK) as [M26|M26].
  { intros _. exact (DOut_CHECK fl a b y u R (QCk M26)). }
  destruct (Z.eqb_spec (is_mode (w_s u)) LENGTH) as [M27|M27]; [contradiction|].
  destruct (Z.eqb_spec (is_mode (w_s u)) DONE) as [M28|M28].
  { intros _. exact (DOut_LockH T3 fl _ a b y u LockH_DONE R I). }
  destruct (Z.eqb_spec (is_mode (w_s u)) BAD) as [M29|M29].
  { intros _. exact (DOut_LockH T3 fl _ a b y u LockH_BAD R I). }
  destruct (Z.eqb_spec (is_mode (w_s u)) MEM) as [M30|M30].
  { intros _. exact (DOut_LockH T3 fl _ a b y u LockH_MEM R I). }
  intros _. exact (DOut_LockH T3 fl _ a b y u LockH_SYNC R I).
Qed.

(** After CHECK's accounting. *)
Definition QHC (y : iw) : Prop :=
  let m := is_mode (w_s y) in m = LENGTH \/ m = DONE \/ m = BAD \/ m = MEM \/ m = SYNC.

Theorem dispatch_relHC : forall fl a b y u, RelHC a b y u -> QHC y -> DOut fl a b (dispatch ivar_slow fl) y u.
Proof.
  intros fl a b y u R Q.
  assert (Em : is_mode (w_s y) = is_mode (w_s u)) by (rewrite (rc_s _ _ _ _ R); reflexivity).
  unfold QHC in Q. rewrite Em in Q.
  unfold DOut. cbv [dispatch abind gs]. rewrite Em.
  destruct (Z.eqb_spec (is_mode (w_s u)) HEAD) as [M|M];
    [exfalso; rewrite M in Q; unfold HEAD, LENGTH, DONE, BAD, MEM, SYNC in Q; lia|].
  destruct (Z.eqb_spec (is_mode (w_s u)) FLAGS) as [M1|M1];
    [exfalso; rewrite M1 in Q; unfold FLAGS, LENGTH, DONE, BAD, MEM, SYNC in Q; lia|].
  destruct (Z.eqb_spec (is_mode (w_s u)) TIME) as [M2|M2];
    [exfalso; rewrite M2 in Q; unfold TIME, LENGTH, DONE, BAD, MEM, SYNC in Q; lia|].
  destruct (Z.eqb_spec (is_mode (w_s u)) OS) as [M3|M3];
    [exfalso; rewrite M3 in Q; unfold OS, LENGTH, DONE, BAD, MEM, SYNC in Q; lia|].
  destruct (Z.eqb_spec (is_mode (w_s u)) EXLEN) as [M4|M4];
    [exfalso; rewrite M4 in Q; unfold EXLEN, LENGTH, DONE, BAD, MEM, SYNC in Q; lia|].
  destruct (Z.eqb_spec (is_mode (w_s u)) EXTRA) as [M5|M5];
    [exfalso; rewrite M5 in Q; unfold EXTRA, LENGTH, DONE, BAD, MEM, SYNC in Q; lia|].
  destruct (Z.eqb_spec (is_mode (w_s u)) NAME) as [M6|M6];
    [exfalso; rewrite M6 in Q; unfold NAME, LENGTH, DONE, BAD, MEM, SYNC in Q; lia|].
  destruct (Z.eqb_spec (is_mode (w_s u)) COMMENT) as [M7|M7];
    [exfalso; rewrite M7 in Q; unfold COMMENT, LENGTH, DONE, BAD, MEM, SYNC in Q; lia|].
  destruct (Z.eqb_spec (is_mode (w_s u)) HCRC) as [M8|M8];
    [exfalso; rewrite M8 in Q; unfold HCRC, LENGTH, DONE, BAD, MEM, SYNC in Q; lia|].
  destruct (Z.eqb_spec (is_mode (w_s u)) DICTID) as [M9|M9];
    [exfalso; rewrite M9 in Q; unfold DICTID, LENGTH, DONE, BAD, MEM, SYNC in Q; lia|].
  destruct (Z.eqb_spec (is_mode (w_s u)) DICT) as [M10|M10];
    [exfalso; rewrite M10 in Q; unfold DICT, LENGTH, DONE, BAD, MEM, SYNC in Q; lia|].
  destruct (Z.eqb_spec (is_mode (w_s u)) TYPE) as [M11|M11];
    [exfalso; rewrite M11 in Q; unfold TYPE, LENGTH, DONE, BAD, MEM, SYNC in Q; lia|].
  destruct (Z.eqb_spec (is_mode (w_s u)) TYPEDO) as [M12|M12];
    [exfalso; rewrite M12 in Q; unfold TYPEDO, LENGTH, DONE, BAD, MEM, SYNC in Q; lia|].
  destruct (Z.eqb_spec (is_mode (w_s u)) STORED) as [M13|M13];
    [exfalso; rewrite M13 in Q; unfold STORED, LENGTH, DONE, BAD, MEM, SYNC in Q; lia|].
  destruct (Z.eqb_spec (is_mode (w_s u)) COPY_) as [M14|M14];
    [exfalso; rewrite M14 in Q; unfold COPY_, LENGTH, DONE, BAD, MEM, SYNC in Q; lia|].
  destruct (Z.eqb_spec (is_mode (w_s u)) COPY) as [M15|M15];
    [exfalso; rewrite M15 in Q; unfold COPY, LENGTH, DONE, BAD, MEM, SYNC in Q; lia|].
  destruct (Z.eqb_spec (is_mode (w_s u)) TABLE) as [M16|M16];
    [exfalso; rewrite M16 in Q; unfold TABLE, LENGTH, DONE, BAD, MEM, SYNC in Q; lia|].
  destruct (Z.eqb_spec (is_mode (w_s u)) LENLENS) as [M17|M17];
    [exfalso; rewrite M17 in Q; unfold LENLENS, LENGTH, DONE, BAD, MEM, SYNC in Q; lia|].
  destruct (Z.eqb_spec (is_mode (w_s u)) CODELENS) as [M18|M18];
    [exfalso; rewrite M18 in Q; unfold CODELENS, LENGTH, DONE, BAD, MEM, SYNC in Q; lia|].
  destruct (Z.eqb_spec (is_mode (w_s u)) LEN_) as [M19|M19];
    [exfalso; rewrite M19 in Q; unfold LEN_, LENGTH, DONE, BAD, MEM, SYNC in Q; lia|].
  destruct (Z.eqb_spec (is_mode (w_s u)) LEN) as [M20|M20];
    [exfalso; rewrite M20 in Q; unfold LEN, LENGTH, DONE, BAD, MEM, SYNC in Q; lia|].
  destruct (Z.eqb_spec (is_mode (w_s u)) LENEXT) as [M21|M21];
    [exfalso; rewrite M21 in Q; unfold LENEXT, LENGTH, DONE, BAD, MEM, SYNC in Q; lia|].
  destruct (Z.eqb_spec (is_mode (w_s u)) DIST) as [M22|M22];
    [exfalso; rewrite M22 in Q; unfold DIST, LENGTH, DONE, BAD, MEM, SYNC in Q; lia|].
  destruct (Z.eqb_spec (is_mode (w_s u)) DISTEXT) as [M23|M23];
    [exfalso; rewrite M23 in Q; unfold DISTEXT, LENGTH, DONE, BAD, MEM, SYNC in Q; lia|].
  destruct (Z.eqb_spec (is_mode (w_s u)) MATCH) as [M24|M24];
    [exfalso; rewrite M24 in Q; unfold MATCH, LENGTH, DONE, BAD, MEM, SYNC in Q; lia|].
  destruct (Z.eqb_spec (is_mode (w_s u)) LIT) as [M25|M25];
    [exfalso; rewrite M25 in Q; unfold LIT, LENGTH, DONE, BAD, MEM, SYNC in Q; lia|].
  destruct (Z.eqb_spec (is_mode (w_s u)) CHECK) as [M26|M26];
    [exfalso; rewrite M26 in Q; unfold CHECK, LENGTH, DONE, BAD, MEM, SYNC in Q; lia|].
  destruct (Z.eqb_spec (is_mode (w_s u)) LENGTH) as [M27|M27].
  { exact (DOut_LockHC fl _ a b y u LockHC_LENGTH R). }
  destruct (Z.eqb_spec (is_mode (w_s u)) DONE) as [M28|M28].
  { exact (DOut_LockHC fl _ a b y u LockHC_DONE R). }
  destruct (Z.eqb_spec (is_mode (w_s u)) BAD) as [M29|M29].
  { exact (DOut_LockHC fl _ a b y u LockHC_BAD R). }
  destruct (Z.eqb_spec (is_mode (w_s u)) MEM) as [M30|M30].
  { exact (DOut_LockHC fl _ a b y u LockHC_MEM R). }
  exact (DOut_LockHC fl _ a b y u LockHC_SYNC R).
Qed.

End RtBudS.
