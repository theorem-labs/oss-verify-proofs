(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5D.GzCallRtcJ3A —        GzCallRtcA's transport at g-residue's result-dependent contract (              ,
                ; F4 design (I), RtM2ZDefsJK F4 r3).  NEW, ADDITIVE: GzCallRtcA is untouched.
    A ZL2W/GzCallJ3 call contract proved at RTCA is one at RTBA, as [callJ2_C_B] / [callJ2c_C_B] do for J2 / J2c.  The
    proofs are GzCallRtcA's, with the post link read at the call's result: [postJ3_G] / [callJ3_G] / [callJ3c_G] for
    any two runtimes over one state type that differ only in ART and rt_frames, and [callJ3_C_B] / [callJ3c_C_B] at
    RTCA -> RTBA.  The post-link transport is a premise of each lemma (it is pointwise in the result). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Exec ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.Frame ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes
  ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RTC_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.RtbArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.RtcArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.ZL2W.GzCallJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.GzCallJ3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.GzCallRtcA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).

(** ** The transport, runtime-free *)
Section TransportG3.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Context {St ptr Cl : Type}.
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
Variables glpreB glpreC : Rts -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.

Hypothesis EBC : forall c s m O sp tp lo, envB c s m O sp tp lo -> envC c s m O sp tp lo.
Hypothesis ECB : forall c s m O sp tp lo, envC c s m O sp tp lo -> envB c s m O sp tp lo.
Hypothesis GPRE : forall Σ c s m O sp tp lo, glpreB Σ c s m O sp tp lo -> glpreC Σ c s m O sp tp lo.

Lemma postJ3_G : forall {A : Type} (glpostB glpostC : A -> Rts -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop),
  (forall r Σ c s m O sp tp lo, glpostC r Σ c s m O sp tp lo -> glpostB r Σ c s m O sp tp lo) ->
  forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K (O' : A -> list (ptr * Z)) R r s' (Σ' : Rts) ms',
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.GzCallJ3.gz_postJ3 RTC envC frame glpostC ra sp
    gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R r s' Σ' ms' ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.GzCallJ3.gz_postJ3 RTB envB frame glpostB ra sp
    gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R r s' Σ' ms'.
Proof.
  intros A glpostB glpostC GP3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R r s' Σ' ms' (HP & HL).
  split; [| exact (GP3 _ _ _ _ _ _ _ _ _ HL)].
  destruct HP as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F' & fc' & m'
                  & Ems & Hfc & Hen & Hfr & Hk & HR).
  exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F', fc', m'.
  exact (conj Ems (conj Hfc (conj (ECB _ _ _ _ _ _ _ Hen) (conj Hfr (conj Hk HR))))).
Qed.

Theorem callJ3_G : forall {A : Type} (glpostB glpostC : A -> Rts -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop),
  (forall r Σ c s m O sp tp lo, glpostC r Σ c s m O sp tp lo -> glpostB r Σ c s m O sp tp lo) ->
  forall pc stk O (act : @M St A) X K (O' : A -> list (ptr * Z)) preB preC R,
  (forall c s m sp a0 a1 a2 a3 a4 a5 a6 a7, preB c s m sp a0 a1 a2 a3 a4 a5 a6 a7 -> preC c s m sp a0 a1 a2 a3 a4 a5 a6 a7) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.GzCallJ3.call_contractJ3 step nexit silent MR
    RTC envC frame glpreC glpostC pc stk O act X K O' preC R ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.GzCallJ3.call_contractJ3 step nexit silent MR
    RTB envB frame glpreB glpostB pc stk O act X K O' preB R.
Proof.
  intros A glpostB glpostC GP3 pc stk O act X K O' preB preC R HPRE H.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
    HE HG HP H1 H2 H3.
  pose proof (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
                Σ (EBC _ _ _ _ _ _ _ HE) (GPRE _ _ _ _ _ _ _ _ HG) (HPRE _ _ _ _ _ _ _ _ _ _ _ _ HP) H1 H2 H3) as HJ.
  eapply JM_G; [exact HJ|].
  intros r s' Σ' ms' Hq. exact (postJ3_G glpostB glpostC GP3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hq).
Qed.

Theorem callJ3c_G : forall (cf : word -> word -> word -> mem -> Prop) {A : Type}
    (glpostB glpostC : A -> Rts -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop),
  (forall r Σ c s m O sp tp lo, glpostC r Σ c s m O sp tp lo -> glpostB r Σ c s m O sp tp lo) ->
  forall pc stk O (act : @M St A) X K (O' : A -> list (ptr * Z)) preB preC R,
  (forall c s m sp a0 a1 a2 a3 a4 a5 a6 a7, preB c s m sp a0 a1 a2 a3 a4 a5 a6 a7 -> preC c s m sp a0 a1 a2 a3 a4 a5 a6 a7) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.GzCallJ3.call_contractJ3c step nexit silent MR
    RTC envC frame glpreC glpostC cf pc stk O act X K O' preC R ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.GzCallJ3.call_contractJ3c step nexit silent MR
    RTB envB frame glpreB glpostB cf pc stk O act X K O' preB R.
Proof.
  intros cf A glpostB glpostC GP3 pc stk O act X K O' preB preC R HPRE H.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
    HE HG HP HCF H1 H2 H3.
  pose proof (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
                Σ (EBC _ _ _ _ _ _ _ HE) (GPRE _ _ _ _ _ _ _ _ HG) (HPRE _ _ _ _ _ _ _ _ _ _ _ _ HP) HCF H1 H2 H3) as HJ.
  eapply JM_G; [exact HJ|].
  intros r s' Σ' ms' Hq. exact (postJ3_G glpostB glpostC GP3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hq).
Qed.
End TransportG3.

(** ** The instance: RTCA -> RTBA *)
Section Transport3.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}
  {LAY : layoutA}.
Local Notation RTBA := (@RTBA CE__ AR__ LAY).
Local Notation RTCA := (@RTCA CE__ AR__ LAY).
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Context {St ptr Cl : Type}.
Variables envB envC : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variables glpreB glpreC : rtsB -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.

Hypothesis EBC : forall c s m O sp tp lo, envB c s m O sp tp lo -> envC c s m O sp tp lo.
Hypothesis ECB : forall c s m O sp tp lo, envC c s m O sp tp lo -> envB c s m O sp tp lo.
Hypothesis GPRE : forall Σ c s m O sp tp lo, glpreB Σ c s m O sp tp lo -> glpreC Σ c s m O sp tp lo.

Theorem callJ3_C_B : forall {A : Type} (glpostB glpostC : A -> rtsB -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop),
  (forall r Σ c s m O sp tp lo, glpostC r Σ c s m O sp tp lo -> glpostB r Σ c s m O sp tp lo) ->
  forall pc stk O (act : @M St A) X K (O' : A -> list (ptr * Z)) preB preC R,
  (forall c s m sp a0 a1 a2 a3 a4 a5 a6 a7, preB c s m sp a0 a1 a2 a3 a4 a5 a6 a7 -> preC c s m sp a0 a1 a2 a3 a4 a5 a6 a7) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.GzCallJ3.call_contractJ3 step nexit silent MR
    RTCA envC frame glpreC glpostC pc stk O act X K O' preC R ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.GzCallJ3.call_contractJ3 step nexit silent MR
    RTBA envB frame glpreB glpostB pc stk O act X K O' preB R.
Proof using CE__ AR__ LAY step nexit silent MR St ptr Cl envB envC frame glpreB glpreC EBC ECB GPRE.
  intros A glpostB glpostC GP3 pc stk O act X K O' preB preC R HPRE H.
  eapply callJ3_G; [exact EBC | exact ECB | exact GPRE | exact GP3 | exact HPRE | exact H].
Qed.

Theorem callJ3c_C_B : forall (cf : word -> word -> word -> mem -> Prop) {A : Type}
    (glpostB glpostC : A -> rtsB -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop),
  (forall r Σ c s m O sp tp lo, glpostC r Σ c s m O sp tp lo -> glpostB r Σ c s m O sp tp lo) ->
  forall pc stk O (act : @M St A) X K (O' : A -> list (ptr * Z)) preB preC R,
  (forall c s m sp a0 a1 a2 a3 a4 a5 a6 a7, preB c s m sp a0 a1 a2 a3 a4 a5 a6 a7 -> preC c s m sp a0 a1 a2 a3 a4 a5 a6 a7) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.GzCallJ3.call_contractJ3c step nexit silent MR
    RTCA envC frame glpreC glpostC cf pc stk O act X K O' preC R ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.GzCallJ3.call_contractJ3c step nexit silent MR
    RTBA envB frame glpreB glpostB cf pc stk O act X K O' preB R.
Proof using CE__ AR__ LAY step nexit silent MR St ptr Cl envB envC frame glpreB glpreC EBC ECB GPRE.
  intros cf A glpostB glpostC GP3 pc stk O act X K O' preB preC R HPRE H.
  eapply callJ3c_G; [exact EBC | exact ECB | exact GPRE | exact GP3 | exact HPRE | exact H].
Qed.
End Transport3.
