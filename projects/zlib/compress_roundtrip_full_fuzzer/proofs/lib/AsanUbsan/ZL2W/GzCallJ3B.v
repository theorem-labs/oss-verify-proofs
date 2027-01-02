(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2W/GzCallJ3B.v from ZL2W/GzCallJ3.v, stage md5                                  *)
(** * ZL2W.GzCallJ3B — the call contract at J with a                  post link (g-residue,           ; F4 design (I),
      notes/f4-fork).  NEW, ADDITIVE: GzCallJB is untouched.
    GzCallJB's call_contractJ2 fixes its post link [glpost] before the call, so a call's credit charge cannot depend on
    what the call did.  F4's cure charges each call what it spends (the window only on the call that allocates it,
    deflate's potential drop, a walk step's own run), so the post link here reads the call's result:
    - [gz_postJ3 glpost]: gz_post on the end machine state, and [glpost r] at the end ghost;
    - [call_contractJ3 glpost], [call_contractJ3c glpost cf]: call_contractJ2 / J2c with that post;
    - [call_contractJ2_3], [call_contractJ2c_3]: every J2 / J2c contract is a J3 / J3c one at the constant link;
    - [call_contractJ3_eq], [call_contractJ3c_eq]: the call at the walk's ghost (J2_eq's twins);
    - [gz_postJ3_split]. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Exec ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.Frame ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB AsanUbsan.ZL2W.GzCallJB.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation wz := (Z_to_bv 64).

Section GzCallJ3R.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Context {St ptr Cl : Type}.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable glpre : rts RT -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.

(** gz_post, and the post link at the call's RESULT and the end ghost *)
Definition gz_postJ3 {A : Type} (glpost : A -> rts RT -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (c : Cl) (s : St) (m : mem) (lo : Z) (X K : list (Z * Z)) (O' : A -> list (ptr * Z))
    (R : A -> St -> mem -> word -> Prop) : A -> St -> rts RT -> machine_state -> Prop :=
  fun r s' Σ' ms' => gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R r s' ms'
                     /\ glpost r Σ' c s' (ms_mem ms') (O' r) sp tp lo.

Definition call_contractJ3 {A : Type} (glpost : A -> rts RT -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop)
    (pc stk : Z) (O : list (ptr * Z)) (act : @M St A) (X K : list (Z * Z))
    (O' : A -> list (ptr * Z)) (pre : Cl -> St -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop)
    (R : A -> St -> mem -> word -> Prop) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  env c s m O sp tp lo ->
  glpre Σ c s m O sp tp lo ->
  pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  JM step nexit silent MR RT act s (gz_postJ3 glpost ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R)
    Σ (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz pc) fc None m (seg_rom psegs)).

(** the caller-frame variant (GzCallJB's call_contractJ2c, at a result-dependent post link) *)
Definition call_contractJ3c {A : Type} (glpost : A -> rts RT -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop)
    (cf : word -> word -> word -> mem -> Prop)
    (pc stk : Z) (O : list (ptr * Z)) (act : @M St A) (X K : list (Z * Z))
    (O' : A -> list (ptr * Z)) (pre : Cl -> St -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop)
    (R : A -> St -> mem -> word -> Prop) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  env c s m O sp tp lo ->
  glpre Σ c s m O sp tp lo ->
  pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  cf ra sp s0 m ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  JM step nexit silent MR RT act s (gz_postJ3 glpost ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R)
    Σ (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz pc) fc None m (seg_rom psegs)).

Lemma gz_postJ3_split : forall {A : Type} glpost ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K
    (O' : A -> list (ptr * Z)) R r s' Σ' ms',
  gz_postJ3 glpost ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R r s' Σ' ms' ->
  gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R r s' ms'
  /\ glpost r Σ' c s' (ms_mem ms') (O' r) sp tp lo.
Proof. intros. exact H. Qed.

(** every J2 / J2c contract is a J3 / J3c one at the constant post link *)
Lemma call_contractJ2_3 : forall {A : Type} glpost (pc stk : Z) (O : list (ptr * Z)) (act : @M St A) (X K : list (Z * Z))
    (O' : A -> list (ptr * Z)) pre R,
  GzCallJB.call_contractJ2 step nexit silent MR RT env frame glpre glpost pc stk O act X K O' pre R ->
  call_contractJ3 (fun _ => glpost) pc stk O act X K O' pre R.
Proof. intros. exact H. Qed.

Lemma call_contractJ2c_3 : forall {A : Type} glpost cf (pc stk : Z) (O : list (ptr * Z)) (act : @M St A)
    (X K : list (Z * Z)) (O' : A -> list (ptr * Z)) pre R,
  GzCallJB.call_contractJ2c step nexit silent MR RT env frame glpre glpost cf pc stk O act X K O' pre R ->
  call_contractJ3c (fun _ => glpost) cf pc stk O act X K O' pre R.
Proof. intros. exact H. Qed.

(** the call at the walk's ghost: the pre link reached through envGJ at [glpre] *)
Lemma call_contractJ3_eq : forall {A : Type} glpost (pc stk : Z) (O : list (ptr * Z)) (act : @M St A) (X K : list (Z * Z))
    (O' : A -> list (ptr * Z)) pre R,
  call_contractJ3 glpost pc stk O act X K O' pre R ->
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σg : rts RT),
  GzCallJB.envGJ RT glpre Σg c s m O sp tp lo ->
  env c s m O sp tp lo ->
  pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  JM step nexit silent MR RT act s (gz_postJ3 glpost ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R)
    Σg (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz pc) fc None m (seg_rom psegs)).
Proof.
  intros A glpost pc stk O act X K O' pre R HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
    s10 s11 t3 t4 t5 t6 F fc m c s lo Σg (Σ & HG & (EA & HM)) HE HP H1 H2 H3.
  eapply (JM_ghost step nexit silent MR RT act s _ Σg Σ).
  - intros c0 Hc0. exact (GH_move RT Σg Σ _ c0 EA HM Hc0).
  - exact (HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
             HE HG HP H1 H2 H3).
Qed.

Lemma call_contractJ3c_eq : forall {A : Type} glpost cf (pc stk : Z) (O : list (ptr * Z)) (act : @M St A)
    (X K : list (Z * Z)) (O' : A -> list (ptr * Z)) pre R,
  call_contractJ3c glpost cf pc stk O act X K O' pre R ->
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σg : rts RT),
  GzCallJB.envGJ RT glpre Σg c s m O sp tp lo ->
  env c s m O sp tp lo ->
  pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  cf ra sp s0 m ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  JM step nexit silent MR RT act s (gz_postJ3 glpost ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R)
    Σg (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz pc) fc None m (seg_rom psegs)).
Proof.
  intros A glpost cf pc stk O act X K O' pre R HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
    s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σg (Σ & HG & (EA & HM)) HE HP HCF H1 H2 H3.
  eapply (JM_ghost step nexit silent MR RT act s _ Σg Σ).
  - intros c0 Hc0. exact (GH_move RT Σg Σ _ c0 EA HM Hc0).
  - exact (HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
             HE HG HP HCF H1 H2 H3).
Qed.
End GzCallJ3R.
