(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.Z1fS2dH — R2W/ZS2d's helpers at every format (pc-inflate,           ;       , Z1 at zlib / raw / auto
      handles, step 2). NEW.

    - [QHz_typedo], [QHz_post]: R2W/UB.R2W.ZS2d.QH_typedo / QH_post for ZL2/UB.ZL2.Z1fDispH.QHz;
    - [PHz_partner]: R2W/UB.R2W.ZS2d.PH_partner for ZL2/UB.ZL2.Z1fTravP.PHz;
    - [RIz_step], [RIz_steps]: R2W/UB.R2W.ZS2d.RI_step(s) for ZL2/UB.ZL2.Z1fSess.RIz (FMT for GZ, PHz for PH), with the same section
      hypotheses, renamed only in their types (the chain twins pass them by the old names H_GZ / H_PH / H_PHC). *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistDisp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTrack.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTrack3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2a.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2W Require Import ZS2Defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistHC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistCK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistComp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZS2c.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs4.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZWinD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZFutT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2d.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import Z1fFmtDefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fTravP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fSess.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fDispH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fHist.
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma QHz_typedo : forall D a b y u, is_mode (w_s y) = TYPEDO -> QHz D a b y u.
Proof.
  intros D a b y u Hm. unfold QHz. cbv zeta. rewrite Hm.
  repeat match goal with
  | |- _ /\ _ => split
  | |- _ => let Hx := fresh "Hx" in intro Hx; cbv in Hx;
            repeat match goal with Hy : _ \/ _ |- _ => destruct Hy as [Hy | Hy] end; discriminate
  end.
Qed.

Lemma QHz_post : forall D a b y u, is_mode (w_s y) = DONE \/ is_mode (w_s y) = BAD \/ is_mode (w_s y) = MEM
  \/ is_mode (w_s y) = SYNC -> QHz D a b y u.
Proof.
  intros D a b y u HM. unfold QHz. cbv zeta.
  destruct HM as [M|[M|[M|M]]]; rewrite M;
    unfold HEAD, FLAGS, TIME, OS, EXLEN, EXTRA, NAME, COMMENT, HCRC, DICTID, DICT, TYPE, TYPEDO, STORED, COPY_,
      COPY, TABLE, LENLENS, CODELENS, LEN_, LEN, LENEXT, DIST, DISTEXT, MATCH, LIT, CHECK, LENGTH, DONE, BAD, MEM,
      SYNC;
    repeat split; try (intros HX; exfalso; lia); lia.
Qed.

Lemma PHz_partner : forall dI dO W V', PHz V' -> PHz (partner dI dO W V').
Proof.
  intros dI dO W V' (P1 & P2). unfold PHz. cbn [w_s w_r partner ir_out ir_left].
  split; [exact P1|]. intros M Hw. specialize (P2 M Hw). lia.
Qed.

Section Run.
  Hypothesis H_GZ : forall w, FMT w ->
    (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> FMT w1)
    /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> FMT w1).
  Hypothesis H_PH : forall w, FMT w -> PHz w ->
    (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> PHz w1)
    /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> PHz w1).
  Hypothesis H_PHC : forall NI NO WN TOT0 w, pinv NI NO WN TOT0 w -> FMT w -> PHC w ->
    (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> PHC w1)
    /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> PHC w1).

  Lemma RIz_step : forall NI NO WN TOT0 w w1, RIz NI NO WN TOT0 w -> dispatch ivar_slow NF w = ARun tt w1 ->
    RIz NI NO WN TOT0 w1.
  Proof.
    intros NI NO WN TOT0 w w1 (PI & G & P & C) Ed. pose proof PI as ((HI & HO) & _).
    destruct (dispatch_ok ivar_slow NF NI NO WN TOT0 HI HO w PI) as (_ & A). rewrite Ed in A. destruct A as (PI1 & _).
    split; [exact PI1|]. split; [exact (proj1 (H_GZ w G) w1 Ed)|].
    split; [exact (proj1 (H_PH w G P) w1 Ed) | exact (proj1 (H_PHC NI NO WN TOT0 w PI G C) w1 Ed)].
  Qed.

  Lemma RIz_steps : forall NI NO WN TOT0 w v, Steps ivar_slow NF w v -> RIz NI NO WN TOT0 w -> RIz NI NO WN TOT0 v.
  Proof.
    intros NI NO WN TOT0 w v H. induction H as [w | w u v Ed _ IH]; intros R; [exact R|].
    exact (IH (RIz_step NI NO WN TOT0 w u R Ed)).
  Qed.
End Run.

End RtBudS.
