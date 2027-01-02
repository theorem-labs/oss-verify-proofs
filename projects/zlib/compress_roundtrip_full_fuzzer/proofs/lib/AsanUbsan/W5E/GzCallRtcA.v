(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* B twin (      ,           ;           s2: the K-spec bridge RTCA -> RTBA at B; the comments below are the A text's history, its names mapped to B, its md5s A's):        's                  with       's                   over                 , md5                                  *)
(** * W5D.GzCallRtcA —                   (                 RTC; the boundary's (B4),               /       ).  NEW.
    A J-level call contract proved at the runtime for the call is one at the runtime outside it:
    - J's ghost reads the runtime only through ASTA (rt_allow, ARTM), which the two share, so GH and JM at the two are
      the same by conversion;
    - what changes is the env, the entry / exit links (at a named state), and the precondition.
    r2 (          s2: runtime-free first, so RT-both's carry is smaller): the transport is proved ONCE in Section
    TransportG, for any two runtimes over one state type that differ only in ART and rt_frames
    (RTB := mkRTS Rts ARTB ARTM live framesB allow sp0 credit vsh, RTC the same with ARTC / framesC): [callJ2_G] for
    GzCallJB.call_contractJ2 and [callJ2c_G] for call_contractJ2c.  RTBA and RTCA (W5D/RtbArA, RtcArA) are such a pair
    by conversion, and [callJ2_C_B] / [callJ2c_C_B] (r1's statements, unchanged) are the instance; so is W5BB's pair
    for RT-both, once it exists. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Exec ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.Frame ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes
  ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTC_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.RtbArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.RtcArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.GzCallJB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).

(** ** The transport, runtime-free *)
Section TransportG.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Context {St ptr Cl : Type}.
(** the two runtimes: one state type, every field shared but ART and rt_frames *)
Variable Rts : Type.
Variables ARTB ARTC : Rts -> mem -> Prop.
Variable ARTM : Rts -> Model -> Prop.
Variable live : Rts -> list (Z * Z).
Variables framesB framesC : Rts -> list (Z * nat).
Variable allow : Rts -> list (Z * Z).
Variables sp0 credit : Rts -> Z.
Variable vsh : Rts -> list byte.
Local Notation RTB := (mkRTS Rts ARTB ARTM live framesB allow sp0 credit vsh).
Local Notation RTC := (mkRTS Rts ARTC ARTM live framesC allow sp0 credit vsh).
Variables envB envC : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variables glpreB glpostB glpreC glpostC : Rts -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.

Hypothesis EBC : forall c s m O sp tp lo, envB c s m O sp tp lo -> envC c s m O sp tp lo.
Hypothesis ECB : forall c s m O sp tp lo, envC c s m O sp tp lo -> envB c s m O sp tp lo.
Hypothesis GPRE : forall Σ c s m O sp tp lo, glpreB Σ c s m O sp tp lo -> glpreC Σ c s m O sp tp lo.
Hypothesis GPOST : forall Σ c s m O sp tp lo, glpostC Σ c s m O sp tp lo -> glpostB Σ c s m O sp tp lo.

(** the post: the env at the return and the exit link move C -> B *)
Lemma postJ2_G : forall {A : Type} ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K
    (O' : A -> list (ptr * Z)) R r s' (Σ' : Rts) ms',
  @gz_postJ2 RTC St ptr Cl envC frame glpostC A ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R
    r s' Σ' ms' ->
  @gz_postJ2 RTB St ptr Cl envB frame glpostB A ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R
    r s' Σ' ms'.
Proof.
  intros A ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R r s' Σ' ms' (HP & HL).
  split; [| exact (GPOST _ _ _ _ _ _ _ _ HL)].
  destruct HP as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F' & fc' & m'
                  & Ems & Hfc & Hen & Hfr & Hk & HR).
  exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F', fc', m'.
  exact (conj Ems (conj Hfc (conj (ECB _ _ _ _ _ _ _ Hen) (conj Hfr (conj Hk HR))))).
Qed.

(** the ghost: JM at RTC is JM at RTB, with the post moved *)
Lemma JM_G : forall {A : Type} (act : ubsan_halts.Spec.Monad.M St A) s (QC QB : A -> St -> Rts -> machine_state -> Prop)
  (Σ : Rts) ms,
  JM step nexit silent MR RTC act s QC Σ ms ->
  (forall a s' Σ' ms', QC a s' Σ' ms' -> QB a s' Σ' ms') ->
  JM step nexit silent MR RTB act s QB Σ ms.
Proof.
  intros A act s QC QB Σ ms H HQ c HG. eapply J_mono; [exact (H c HG)|].
  intros a s' c' (Σ' & ms' & HG' & Hq). exists Σ', ms'. split; [exact HG'| exact (HQ _ _ _ _ Hq)].
Qed.

Theorem callJ2_G : forall {A : Type} pc stk O (act : @M St A) X K (O' : A -> list (ptr * Z)) preB preC R,
  (forall c s m sp a0 a1 a2 a3 a4 a5 a6 a7, preB c s m sp a0 a1 a2 a3 a4 a5 a6 a7 -> preC c s m sp a0 a1 a2 a3 a4 a5 a6 a7) ->
  call_contractJ2 step nexit silent MR RTC envC frame glpreC glpostC pc stk O act X K O' preC R ->
  call_contractJ2 step nexit silent MR RTB envB frame glpreB glpostB pc stk O act X K O' preB R.
Proof.
  intros A pc stk O act X K O' preB preC R HPRE H.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
    HE HG HP H1 H2 H3.
  pose proof (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
                Σ (EBC _ _ _ _ _ _ _ HE) (GPRE _ _ _ _ _ _ _ _ HG) (HPRE _ _ _ _ _ _ _ _ _ _ _ _ HP) H1 H2 H3) as HJ.
  eapply JM_G; [exact HJ|].
  intros r s' Σ' ms' Hq. exact (postJ2_G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hq).
Qed.

Theorem callJ2c_G : forall (cf : word -> word -> word -> mem -> Prop) {A : Type} pc stk O (act : @M St A) X K
    (O' : A -> list (ptr * Z)) preB preC R,
  (forall c s m sp a0 a1 a2 a3 a4 a5 a6 a7, preB c s m sp a0 a1 a2 a3 a4 a5 a6 a7 -> preC c s m sp a0 a1 a2 a3 a4 a5 a6 a7) ->
  call_contractJ2c step nexit silent MR RTC envC frame glpreC glpostC cf pc stk O act X K O' preC R ->
  call_contractJ2c step nexit silent MR RTB envB frame glpreB glpostB cf pc stk O act X K O' preB R.
Proof.
  intros cf A pc stk O act X K O' preB preC R HPRE H.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
    HE HG HP HCF H1 H2 H3.
  pose proof (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
                Σ (EBC _ _ _ _ _ _ _ HE) (GPRE _ _ _ _ _ _ _ _ HG) (HPRE _ _ _ _ _ _ _ _ _ _ _ _ HP) HCF H1 H2 H3) as HJ.
  eapply JM_G; [exact HJ|].
  intros r s' Σ' ms' Hq. exact (postJ2_G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hq).
Qed.
End TransportG.

(** ** The instance: RTCA -> RTBA (r1's statements) *)
Section Transport.
Context {CE__ : Ceiling} {AR__ : RtMSpecA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@RTBA CE__ AR__ LAY).
Local Notation RTCA := (@RTCA CE__ AR__ LAY).
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Context {St ptr Cl : Type}.
Variables envB envC : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variables glpreB glpostB glpreC glpostC : rtsB -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.

Hypothesis EBC : forall c s m O sp tp lo, envB c s m O sp tp lo -> envC c s m O sp tp lo.
Hypothesis ECB : forall c s m O sp tp lo, envC c s m O sp tp lo -> envB c s m O sp tp lo.
Hypothesis GPRE : forall Σ c s m O sp tp lo, glpreB Σ c s m O sp tp lo -> glpreC Σ c s m O sp tp lo.
Hypothesis GPOST : forall Σ c s m O sp tp lo, glpostC Σ c s m O sp tp lo -> glpostB Σ c s m O sp tp lo.

Lemma postJ2_C_B : forall {A : Type} ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K
    (O' : A -> list (ptr * Z)) R r s' (Σ' : rtsB) ms',
  @gz_postJ2 RTCA St ptr Cl envC frame glpostC A ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R
    r s' Σ' ms' ->
  @gz_postJ2 RTBA St ptr Cl envB frame glpostB A ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R
    r s' Σ' ms'.
Proof. intros. eapply postJ2_G; [exact ECB | exact GPOST | eassumption]. Qed.

Lemma JM_C_B : forall {A : Type} (act : ubsan_halts.Spec.Monad.M St A) s (QC QB : A -> St -> rtsB -> machine_state ->
  Prop) (Σ : rtsB) ms,
  JM step nexit silent MR RTCA act s QC Σ ms ->
  (forall a s' Σ' ms', QC a s' Σ' ms' -> QB a s' Σ' ms') ->
  JM step nexit silent MR RTBA act s QB Σ ms.
Proof. intros A act s QC QB Σ ms H HQ. eapply JM_G; [exact H | exact HQ]. Qed.

Theorem callJ2_C_B : forall {A : Type} pc stk O (act : @M St A) X K (O' : A -> list (ptr * Z)) preB preC R,
  (forall c s m sp a0 a1 a2 a3 a4 a5 a6 a7, preB c s m sp a0 a1 a2 a3 a4 a5 a6 a7 -> preC c s m sp a0 a1 a2 a3 a4 a5 a6 a7) ->
  call_contractJ2 step nexit silent MR RTCA envC frame glpreC glpostC pc stk O act X K O' preC R ->
  call_contractJ2 step nexit silent MR RTBA envB frame glpreB glpostB pc stk O act X K O' preB R.
Proof.
  intros A pc stk O act X K O' preB preC R HPRE H.
  eapply callJ2_G; [exact EBC | exact ECB | exact GPRE | exact GPOST | exact HPRE | exact H].
Qed.

Theorem callJ2c_C_B : forall (cf : word -> word -> word -> mem -> Prop) {A : Type} pc stk O (act : @M St A) X K
    (O' : A -> list (ptr * Z)) preB preC R,
  (forall c s m sp a0 a1 a2 a3 a4 a5 a6 a7, preB c s m sp a0 a1 a2 a3 a4 a5 a6 a7 -> preC c s m sp a0 a1 a2 a3 a4 a5 a6 a7) ->
  call_contractJ2c step nexit silent MR RTCA envC frame glpreC glpostC cf pc stk O act X K O' preC R ->
  call_contractJ2c step nexit silent MR RTBA envB frame glpreB glpostB cf pc stk O act X K O' preB R.
Proof.
  intros cf A pc stk O act X K O' preB preC R HPRE H.
  eapply callJ2c_G; [exact EBC | exact ECB | exact GPRE | exact GPOST | exact HPRE | exact H].
Qed.
End Transport.
