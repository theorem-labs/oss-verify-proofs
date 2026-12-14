(* B twin (       ,           ;                    option (a)):                  over                   , md5                                  *)
(** * ZL2W.RtLawsRtbaXB —                   (          s5a /        s2: the harness K instances RUNINITK / SDONEK /
      RUNENDK at RTBA).  NEW.
    The JK walks' laws (RtM2RunInitJK / RtM2RunJK / RtM2RunEndJK's Section hypotheses LAWS .. GLK_MONO, and JMEVT) at
    the AX instance over RT := RTBA, at an ABSTRACT client-statics parameter [rt_cstatic]:
      env := envAX at (slot5_B, rt_cstatic, flag5_B, allowBA), frameAX / clientAX / ffrAX / ffheldAX (flag5_B),
      ffcells := ffcellsAX, glk := RtEnvBXLawsJK2.glk2.
    Each proof is ZL2W/RtLawsRtba's (            ), word for word: RtLawsRtbaB states its laws at rt_cstatic :=
    client_static, but every one is a generic RtEnvBXLaws / RtEnvBXLawsJK2 lemma, and the runtime facts it passes
    (RtbaLawsA / RtbaSlotsA / RtLawsRtba's ART_* at RTBA) read no rt_cstatic.  So the K instances serve FUZZJ at
    W5D/CstaticNeA.client_static_ne (KFIX) as well as at client_static.  JMEVT_X is ImplJAProofs.JM_evt at
    RtLawsRtbaB.ARTM_ms_RTBA and the instance's MR_mat. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import MState Mem Frame Cells Step Arr Exec ImageA RzCPS Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs asan_ubsan_agrees.Gz.GzRel asan_ubsan_agrees.Gz.GzContracts asan_ubsan_agrees.Gz.GzEnvLaws.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RT_B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_rec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BB.RTB_flag.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageB RtKitB RtM2ShB RtM2FsB RtEnvB0 RtEnvB5 RtEnvBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtEnvBXLaws RtEnvBXLawsJK2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLawsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtEnvLawsJ2B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtLawsRtbaB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Import ListNotations.
Local Open Scope Z_scope.

Module RMS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Module PRG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.
Module L := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLaws.
Module J := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvBXLawsJK2.
Module RSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaSlotsA.
Module RLA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaLawsA.
Module LR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtLawsRtbaB.
Module AAc := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Module IJP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJAProofs.
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

Section LawsRtbaX.
Context {CE__ : Ceiling} {AR__ : RMSA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).
Local Notation St := PRG.PState.
Variable rt_cstatic : Z -> Prop.

Local Notation envR := (envAX (St := St) RMS.gaddr (rts RTBA) (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B RSA.allowBA).
Local Notation frameR := (frameAX (St := St)).
Local Notation clientR := (clientAX (St := St)).
Local Notation ffrR := (ffrAX (St := St)).
Local Notation ffheldR := (ffheldAX (St := St) (rts RTBA) (ART RTBA) (rt_frames RTBA) flag5_B).
Local Notation glkR := (J.glk2 (St := St) RTBA RMS.gaddr (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B RSA.allowBA).

Lemma JMEVT_X : forall step nexit silent MR,
  (forall mm mo mo', MR mm mo -> AAc.same_but_materialized mo mo' -> MR mm mo') ->
  JM_evt_stmt step nexit silent MR RTBA (St := St).
Proof. intros step nexit silent MR MR_mat. eapply IJP.JM_evt; first [exact LR.ARTM_ms_RTBA| exact MR_mat]. Qed.

Lemma LAWS_X : env_laws psegs RMS.gaddr envR frameR clientR.
Proof.
  exact (L.AXL_env_laws _ _ _ _ _ _ _ _ _ _ _ RLA.ART_live_place_RTBA LR.ART_live_disj_RTBA RSA.ART_flag_place_RTBA
           RLA.ART_live_ff_apart_RTBA LR.ART_user_write_RTBA).
Qed.

Lemma CLAWS_X : client_laws envR frameR clientR.
Proof. exact (L.AXL_client_laws _ _ _ _ _ _ _ _ _ _ _). Qed.

Lemma L_cmono_X : forall c s (sp sp' : word) a n, clientR c s sp a n -> bv_unsigned sp' <= bv_unsigned sp ->
  clientR c s sp' a n.
Proof. exact (@L.AXL_cmono St). Qed.

Lemma L_cstate_X : forall c s s' sp a n, clientR c s sp a n -> clientR c s' sp a n.
Proof. exact (@L.AXL_cstate St). Qed.

Lemma L_csub_X : forall c s sp A n A2 n2, clientR c s sp A n -> A <= A2 -> A2 + n2 <= A + n -> 0 <= n2 ->
  clientR c s sp A2 n2.
Proof. exact (@L.AXL_csub St). Qed.

Lemma LSE_X : law_sha_env envR.
Proof. exact (L.AXL_sha_env _ _ _ _ _ _ _ _ _ _ _). Qed.

Lemma LSF_X : law_sha_frame frameR clientR.
Proof. exact (@L.AXL_sha_frame St). Qed.

Lemma LSP_X : law_sha_place envR clientR.
Proof. exact (L.AXL_sha_place _ _ _ _ _ _ _ _ _ _ _). Qed.

Lemma LSA_X : law_sha_apart envR clientR.
Proof. exact (L.AXL_sha_apart _ _ _ _ _ _ _ _ _ _ _ RLA.ART_live_place_RTBA). Qed.

Lemma LFP_X : law_ff_place envR ffrR.
Proof. exact (L.AXL_ff_place _ _ _ _ _ _ _ _ _ _ _). Qed.

Lemma LFF_X : law_ff_frame frameR ffrR.
Proof. exact (@L.AXL_ff_frame St). Qed.

Lemma LF8_X : law_ffheld_frame envR frameR ffcellsAX ffheldR.
Proof.
  exact (L.AXL_ffheld_frame _ _ _ _ _ _ _ _ _ _ _ RSA.ART_flag_place_RTBA LR.ART_flag_set_RTBA LR.ART_flag_frames_RTBA).
Qed.

Lemma LF9_X : law_ffcells_apart envR clientR ffrR ffcellsAX.
Proof. exact (L.AXL_ffcells_apart _ _ _ _ _ _ _ _ _ _ _ RSA.ART_flag_place_RTBA RLA.ART_live_ff_apart_RTBA). Qed.

Lemma JLAWS_X : forall k R, RtEnvLawsJ2B.env_lawsJ2 RTBA RMS.gaddr envR clientR ffrR (glkR k R).
Proof.
  intros k R.
  refine (J.AXJK2_env_laws (St := St) RTBA RMS.gaddr (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
            (rt_ceil RTBA) slot5_B rt_cstatic flag5_B RSA.allowBA _ _ _ _ _ _ k R).
  - exact RLA.ART_live_place_RTBA.
  - exact LR.ART_live_disj_RTBA.
  - exact RSA.ART_flag_place_RTBA.
  - exact RLA.ART_live_ff_apart_RTBA.
  - exact LR.ART_user_write_RTBA.
  - intros Σ m m' W f H SL MU SUB WM MI. exists Σ.
    split; [exact (LR.slot_shadow_RTBA Σ m m' W f H SL MU SUB WM)|].
    split; [| split; reflexivity].
    exact (conj eq_refl (conj eq_refl (conj eq_refl (conj (fun f h => h) (conj eq_refl (conj (fun h => h)
             (conj eq_refl (fun mo h => h)))))))).
Qed.

Lemma GLK_MONO_X : forall k k' R Σ c s m O sp tp lo, k' <= k -> glkR k R Σ c s m O sp tp lo ->
  glkR k' R Σ c s m O sp tp lo.
Proof.
  intros k k' R Σ c s m O sp tp lo HK H.
  exact (J.glk2_mono _ _ _ _ _ _ _ _ _ _ _ k k' R R Σ c s m O sp tp lo HK (Z.le_refl R) H).
Qed.
End LawsRtbaX.
