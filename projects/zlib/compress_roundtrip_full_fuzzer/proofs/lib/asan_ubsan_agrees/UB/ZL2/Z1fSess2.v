(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.Z1fSess2 — two more call-boundary facts at every format (pc-inflate,           ;       , Z1 at zlib / raw /
      auto handles, step 2). NEW.

    - [KEEP_stepsF]: R2W/ZS2i.KEEP_steps with FMT for GZ (the same section hypotheses, renamed in their types only);
    - [SIzF_leaveG]: ZL2/UB.ZL2.Z1fSess.SIzF_leaveF with KEEP asked only at FMT states (R2W/UB.R2W.ZS2m.SIz_leave's form), at any
      flush of the last trip. *)

From Stdlib Require Import ZArith List Bool Lia Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarbBase.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvLoop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvApi.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ModelRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import AdlerModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2d.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2f.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2iH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2W Require Import ZS2Defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2m.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import Z1fFmtDefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fTravP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fTravG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fSess.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsUH.
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Section KeepS.
  Variable WB : Z.
  Hypothesis H_GZ : forall w, FMT w ->
    (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> FMT w1)
    /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> FMT w1).
  Hypothesis H_KEEP : forall w, FMT w -> is_wbits (w_s w) = WB ->
    (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> KEEP w w1)
    /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> KEEP w w1).

  Lemma KEEP_transF : forall a b c, KEEP a b -> KEEP b c -> KEEP a c.
  Proof.
    intros a b c (A1 & A2 & A3 & A4 & A5 & A6 & A7) (B1 & B2 & B3 & B4 & B5 & B6 & B7).
    repeat split; congruence.
  Qed.

  Lemma KEEP_stepsF : forall w v, Steps ivar_slow NF w v -> FMT w -> is_wbits (w_s w) = WB -> KEEP w v.
  Proof.
    intros w v H. induction H as [w | w u v Ed _ IH]; intros G Hb; [repeat split|].
    pose proof (proj1 (H_KEEP w G Hb) u Ed) as K.
    apply (KEEP_transF w u v K). apply IH; [exact (proj1 (H_GZ w G) u Ed)|].
    destruct K as (K1 & _). rewrite K1. exact Hb.
  Qed.
End KeepS.

Section LeaveG.
  Variables (WB fl : Z).
  Hypothesis LEAVE : leave_ui_stmt.
  Hypothesis H_KEEPg : forall w, FMT w -> is_wbits (w_s w) = WB ->
    forall w1, dispatch ivar_slow fl w = ALeave w1 -> KEEP w w1.

  Theorem SIzF_leaveG : forall NI NO WN TOT Vm V' ans s1 zr asked, RIz NI NO WN TOT Vm -> is_wbits (w_s Vm) = WB ->
    dispatch ivar_slow fl Vm = ALeave V' -> inf_leave_p ans NF V' = ((s1, zr), asked) -> SIzF WB s1 /\ zret_ok zr.
  Proof.
    intros NI NO WN TOT Vm V' ans s1 zr asked (PI & G & PZ & _) Hwb Ev El.
    pose proof PI as ((HI & HO) & _).
    destruct (dispatch_ok ivar_slow fl NI NO WN TOT HI HO Vm PI) as (_ & AP). rewrite Ev in AP.
    destruct AP as (LR & SI0 & BI & CK & _).
    assert (XP : XPOST NI NO WN TOT V') by (split; [exact LR|]; split; [exact SI0|]; split; [exact BI | exact CK]).
    destruct (oracle_for ans) as (o & k & Ho).
    pose proof (LEAVE hst hz_hooks NF NI NO WN TOT V' HI HO XP (mkHS o k [] false) I) as H.
    rewrite inf_leave_hz, Ho, El in H. cbn [mall fst snd] in H. destruct H as (HU & HZ).
    split; [| exact HZ]. split; [exact HU|].
    destruct (leave_keep3 ans NF V' s1 zr asked El) as (K1 & K2 & K3 & K4).
    pose proof (proj2 (FMT_dispatch fl Vm G) V' Ev) as (F1 & F2).
    pose proof (proj2 (PHz_dispatch fl Vm PZ) V' Ev) as (P1 & _).
    destruct (H_KEEPg Vm G Hwb V' Ev) as (KV & _).
    pose proof (leave_check_canon ans NF V' s1 zr asked El) as CC.
    split; [| split; [| rewrite K1, KV; exact Hwb]].
    - unfold FMTs. split.
      + intros F. intros. destruct K4 as [K4 | K4]; [| exfalso; congruence].
        apply CC; [rewrite <- K3; exact F|].
        apply F1; first [ (rewrite <- K3; exact F) | (rewrite <- K4; assumption) ].
      + intros E. rewrite K3. destruct K4 as [K4 | K4].
        * apply F2. rewrite <- K4. exact E.
        * exfalso. rewrite K4 in E. unfold MEM, TIME, OS, EXLEN, EXTRA, NAME, COMMENT, HCRC in E. lia.
    - intros E. rewrite K2. destruct K4 as [K4 | K4].
      + apply P1. rewrite <- K4. exact E.
      + exfalso. rewrite K4 in E. unfold MEM, LENGTH in E. lia.
  Qed.
End LeaveG.

End RtBudS.
