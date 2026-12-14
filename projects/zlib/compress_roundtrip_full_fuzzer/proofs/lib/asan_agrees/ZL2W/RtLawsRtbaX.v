(** * ZL2W.RtLawsRtbaX —                   (          s5a /        s2: the harness K instances RUNINITK / SDONEK /
      RUNENDK at RTBA).  NEW.
    The JK walks' laws (RtM2RunInitJK / RtM2RunJK / RtM2RunEndJK's Section hypotheses LAWS .. GLK_MONO, and JMEVT) at
    the AX instance over RT := RTBA, at an ABSTRACT client-statics parameter [rt_cstatic]:
      env := envAX at (slot5_B, rt_cstatic, flag5_B, allowBA), frameAX / clientAX / ffrAX / ffheldAX (flag5_B),
      ffcells := ffcellsAX, glk := RtEnvAXLawsJK2.glk2.
    Each proof is ZL2W/RtLawsRtba's (            ), word for word: RtLawsRtba states its laws at rt_cstatic :=
    client_static, but every one is a generic RtEnvAXLaws / RtEnvAXLawsJK2 lemma, and the runtime facts it passes
    (RtbaLawsA / RtbaSlotsA / RtLawsRtba's ART_* at RTBA) read no rt_cstatic.  So the K instances serve FUZZJ at
    W5D/CstaticNeA.client_static_ne (KFIX) as well as at client_static.  JMEVT_X is ImplJAProofs.JM_evt at
    RtLawsRtba.ARTM_ms_RTBA and the instance's MR_mat. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import MState Mem Frame Cells Step Arr Exec ImageA RzCPS Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs plain_halts.Gz.GzRel plain_halts.Gz.GzContracts plain_halts.Gz.GzEnvLaws.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_rec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_flag.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtImageA RtKitA RtM2ShA RtM2FsA RtEnvA0 RtEnvA5 RtEnvAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtEnvAXLaws RtEnvAXLawsJK2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbArA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLawsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtEnvLawsJ2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtLawsRtba.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.AsanAcct.
Import ListNotations.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module RMS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec expanded *)
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
(* kitfix4 alias stage: Module PRG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog expanded *)
(* kitfix4 alias stage: Module L := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws expanded *)
(* kitfix4 alias stage: Module J := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLawsJK2 expanded *)
(* kitfix4 alias stage: Module RSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA expanded *)
(* kitfix4 alias stage: Module RLA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLawsA expanded *)
(* kitfix4 alias stage: Module LR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtba expanded *)
(* kitfix4 alias stage: Module AAc := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.AsanAcct expanded *)
(* kitfix4 alias stage: Module IJP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs expanded *)
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.

Section LawsRtbaX.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).
Local Notation St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState.
Variable rt_cstatic : Z -> Prop.

Local Notation envR := (envAX (St := St) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (rts RTBA) (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.allowBA).
Local Notation frameR := (frameAX (St := St)).
Local Notation clientR := (clientAX (St := St)).
Local Notation ffrR := (ffrAX (St := St)).
Local Notation ffheldR := (ffheldAX (St := St) (rts RTBA) (ART RTBA) (rt_frames RTBA) flag5_B).
Local Notation glkR := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLawsJK2.glk2 (St := St) RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
                         (rt_ceil RTBA) slot5_B rt_cstatic flag5_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.allowBA).

Lemma JMEVT_X : forall step nexit silent MR,
  (forall mm mo mo', MR mm mo -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.AsanAcct.same_but_materialized mo mo' -> MR mm mo') ->
  JM_evt_stmt step nexit silent MR RTBA (St := St).
Proof. intros step nexit silent MR MR_mat. eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs.JM_evt; first [exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtba.ARTM_ms_RTBA| exact MR_mat]. Qed.

Lemma LAWS_X : env_laws psegs OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr envR frameR clientR.
Proof.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_env_laws _ _ _ _ _ _ _ _ _ _ _ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLawsA.ART_live_place_RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtba.ART_live_disj_RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.ART_flag_place_RTBA
           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLawsA.ART_live_ff_apart_RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtba.ART_user_write_RTBA).
Qed.

Lemma CLAWS_X : client_laws envR frameR clientR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_client_laws _ _ _ _ _ _ _ _ _ _ _). Qed.

Lemma L_cmono_X : forall c s (sp sp' : word) a n, clientR c s sp a n -> bv_unsigned sp' <= bv_unsigned sp ->
  clientR c s sp' a n.
Proof. exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_cmono St). Qed.

Lemma L_cstate_X : forall c s s' sp a n, clientR c s sp a n -> clientR c s' sp a n.
Proof. exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_cstate St). Qed.

Lemma L_csub_X : forall c s sp A n A2 n2, clientR c s sp A n -> A <= A2 -> A2 + n2 <= A + n -> 0 <= n2 ->
  clientR c s sp A2 n2.
Proof. exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_csub St). Qed.

Lemma LSE_X : law_sha_env envR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_sha_env _ _ _ _ _ _ _ _ _ _ _). Qed.

Lemma LSF_X : law_sha_frame frameR clientR.
Proof. exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_sha_frame St). Qed.

Lemma LSP_X : law_sha_place envR clientR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_sha_place _ _ _ _ _ _ _ _ _ _ _). Qed.

Lemma LSA_X : law_sha_apart envR clientR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_sha_apart _ _ _ _ _ _ _ _ _ _ _ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLawsA.ART_live_place_RTBA). Qed.

Lemma LFP_X : law_ff_place envR ffrR.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_ff_place _ _ _ _ _ _ _ _ _ _ _). Qed.

Lemma LFF_X : law_ff_frame frameR ffrR.
Proof. exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_ff_frame St). Qed.

Lemma LF8_X : law_ffheld_frame envR frameR ffcellsAX ffheldR.
Proof.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_ffheld_frame _ _ _ _ _ _ _ _ _ _ _ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.ART_flag_place_RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtba.ART_flag_set_RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtba.ART_flag_frames_RTBA).
Qed.

Lemma LF9_X : law_ffcells_apart envR clientR ffrR ffcellsAX.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLaws.AXL_ffcells_apart _ _ _ _ _ _ _ _ _ _ _ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.ART_flag_place_RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLawsA.ART_live_ff_apart_RTBA). Qed.

Lemma JLAWS_X : forall k R, RtEnvLawsJ2.env_lawsJ2 RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr envR clientR ffrR (glkR k R).
Proof.
  intros k R.
  refine (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLawsJK2.AXJK2_env_laws (St := St) RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA)
            (rt_ceil RTBA) slot5_B rt_cstatic flag5_B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.allowBA _ _ _ _ _ _ k R).
  - exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLawsA.ART_live_place_RTBA.
  - exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtba.ART_live_disj_RTBA.
  - exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaSlotsA.ART_flag_place_RTBA.
  - exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RtbaLawsA.ART_live_ff_apart_RTBA.
  - exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtba.ART_user_write_RTBA.
  - intros Σ m m' W f H SL MU SUB WM MI. exists Σ.
    split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtLawsRtba.slot_shadow_RTBA Σ m m' W f H SL MU SUB WM)|].
    split; [| split; reflexivity].
    exact (conj eq_refl (conj eq_refl (conj eq_refl (conj (fun f h => h) (conj eq_refl (conj (fun h => h)
             (conj eq_refl (fun mo h => h)))))))).
Qed.

Lemma GLK_MONO_X : forall k k' R Σ c s m O sp tp lo, k' <= k -> glkR k R Σ c s m O sp tp lo ->
  glkR k' R Σ c s m O sp tp lo.
Proof.
  intros k k' R Σ c s m O sp tp lo HK H.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtEnvAXLawsJK2.glk2_mono _ _ _ _ _ _ _ _ _ _ _ k k' R R Σ c s m O sp tp lo HK (Z.le_refl R) H).
Qed.
End LawsRtbaX.
