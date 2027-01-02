(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2W/GzCallJB.v from ZL2W/GzCallJ.v, stage md5                                  *)
(** * ZL2W.GzCallJB — Gz/GzContracts' generic call contract at J (      ,           ; R1 option 2; g-residue's
             ask,            blocking).  NEW.  STATEMENTS ONLY.

    [call_contract segs env frame pc stk O act X K O' pre R] (Gz/GzContracts l.315) with the walk-level judgment JM
    (W5D/ImplJA) in place of implM, at the round trip's ASan image:
    - [gl Σ c s m]: the GHOST LINK, the one new parameter.  It says how the walk's runtime ghost [Σ] relates to the
      client [c], the state and the memory.  At RtEnvBX the natural instance is envAX's own body at Σ (envAX is
      "exists Σ, ...", so the link names that Σ), but the choice is the instance's.
    - [gz_postJ]: GzContracts' gz_post on the end machine state, and the ghost link at the end ghost [Σ'].
    - [call_contractJ]: the pre adds the ghost link at the call's ghost [Σ]; the post is gz_postJ.
    Everything else is call_contract's, word for word.  A walk composes these calls by ImplJAProofs' JM_bind, as it
    composed call_contract's by implM_bind.
    r3 (                        ,           s4): ADDITIVE Section GzCallJ2 at the end, two links (pre / post).
    r4 (                        ,           catch 11 (b)): ADDITIVE Section GzCallJ3 at the end, call_contractJ2c
    (one caller-frame premise cf ra sp s0 m), call_contractJ2_c (every call_contractJ2 is one), call_contractJ2c_eq. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation wz := (Z_to_bv 64).

Section GzCallJB.
(** the J instance and the runtime record *)
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Context {St ptr Cl : Type}.
(** call_contract's env / frame *)
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
(** the ghost link.  r2 (g-residue       ): it takes env's four arguments (O sp tp lo), so a walk can restart its
    invariant at ITS arguments after a call (at AX: gl := envAXS, env = exists Σ, gl Σ .. by envAX_S) *)
Variable gl : rts RT -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.

(** gz_post, and the ghost link at the end ghost, at the post's env arguments *)
Definition gz_postJ {A : Type} (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (c : Cl) (s : St) (m : mem) (lo : Z) (X K : list (Z * Z)) (O' : A -> list (ptr * Z))
    (R : A -> St -> mem -> word -> Prop) : A -> St -> rts RT -> machine_state -> Prop :=
  fun r s' Σ' ms' => gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R r s' ms'
                     /\ gl Σ' c s' (ms_mem ms') (O' r) sp tp lo.

(** call_contract at JM: the call's ghost [Σ] linked at the pre, gz_postJ at the post *)
Definition call_contractJ {A : Type} (pc stk : Z) (O : list (ptr * Z)) (act : @M St A) (X K : list (Z * Z))
    (O' : A -> list (ptr * Z)) (pre : Cl -> St -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop)
    (R : A -> St -> mem -> word -> Prop) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  env c s m O sp tp lo ->
  gl Σ c s m O sp tp lo ->
  pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  JM step nexit silent MR RT act s (gz_postJ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R)
    Σ (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz pc) fc None m (seg_rom psegs)).

(** the post's two halves, for a walk that reads them apart *)
Lemma gz_postJ_split : forall {A : Type} ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K
    (O' : A -> list (ptr * Z)) R r s' Σ' ms',
  gz_postJ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R r s' Σ' ms' ->
  gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R r s' ms'
  /\ gl Σ' c s' (ms_mem ms') (O' r) sp tp lo.
Proof. intros. exact H. Qed.

(** r1 (             , note-ghost-route; ADDITIVE): the ghost need not be tracked between calls.  GH reads the ghost
    only through rt_allow and ARTM, so a walk carries [GHeq Σg Σ] (its JM ghost Σg against env's Σ) beside env, keeps
    it across each env-law step by [GHeq_step] (from r14's two rt_sameX conjuncts), and switches the ghost only AT a
    call: [call_contractJ_eq] is call_contractJ at the walk's ghost, by ImplJAProofs' JM_ghost + GH_move. *)
Definition GHeq (Σg Σ : rts RT) : Prop :=
  rt_allow RT Σ = rt_allow RT Σg /\ forall mo, ARTM RT Σg mo -> ARTM RT Σ mo.

Lemma GHeq_refl : forall Σ, GHeq Σ Σ.
Proof. intros Σ. split; [reflexivity| intros mo H; exact H]. Qed.

Lemma GHeq_step : forall Σg Σ Σ', GHeq Σg Σ ->
  rt_allow RT Σ' = rt_allow RT Σ -> (forall mo, ARTM RT Σ mo -> ARTM RT Σ' mo) -> GHeq Σg Σ'.
Proof. intros Σg Σ Σ' (E & H) E' H'. split; [rewrite E'; exact E| intros mo Hm; exact (H' mo (H mo Hm))]. Qed.

(** r2 (g-residue       ): the walks' generic invariant beside env: the link holds at SOME runtime state that is
    GH-equivalent to the walk's JM ghost [Σg], at the walk's own env arguments *)
Definition envGJ (Σg : rts RT) (c : Cl) (s : St) (m : mem) (O : list (ptr * Z)) (sp tp : word) (lo : Z) : Prop :=
  exists Σ, gl Σ c s m O sp tp lo /\ GHeq Σg Σ.

(** a post's link at its own ghost restarts the invariant (GHeq_refl) *)
Lemma envGJ_of_gl : forall Σ c s m O sp tp lo, gl Σ c s m O sp tp lo -> envGJ Σ c s m O sp tp lo.
Proof. intros Σ c s m O sp tp lo H. exists Σ. split; [exact H| apply GHeq_refl]. Qed.

(** an env-law step that moves the runtime state Σ to Σ' with r14's two conjuncts keeps the invariant *)
Lemma envGJ_step : forall Σg c s m O sp tp lo c' s' m' O' sp' tp' lo',
  envGJ Σg c s m O sp tp lo ->
  (forall Σ, gl Σ c s m O sp tp lo -> exists Σ', gl Σ' c' s' m' O' sp' tp' lo'
                                          /\ rt_allow RT Σ' = rt_allow RT Σ /\ forall mo, ARTM RT Σ mo -> ARTM RT Σ' mo) ->
  envGJ Σg c' s' m' O' sp' tp' lo'.
Proof.
  intros Σg c s m O sp tp lo c' s' m' O' sp' tp' lo' (Σ & HG & HQ) HL.
  destruct (HL Σ HG) as (Σ' & HG' & EA & HM). exists Σ'. split; [exact HG'| exact (GHeq_step Σg Σ Σ' HQ EA HM)].
Qed.

Lemma call_contractJ_eq : forall {A : Type} (pc stk : Z) (O : list (ptr * Z)) (act : @M St A) (X K : list (Z * Z))
    (O' : A -> list (ptr * Z)) pre R,
  call_contractJ pc stk O act X K O' pre R ->
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σg : rts RT),
  envGJ Σg c s m O sp tp lo ->
  env c s m O sp tp lo ->
  pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  JM step nexit silent MR RT act s (gz_postJ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R)
    Σg (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz pc) fc None m (seg_rom psegs)).
Proof.
  intros A pc stk O act X K O' pre R HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 F fc m c s lo Σg (Σ & HG & (EA & HM)) HE HP H1 H2 H3.
  eapply (JM_ghost step nexit silent MR RT act s _ Σg Σ).
  - intros c0 Hc0. exact (GH_move RT Σg Σ _ c0 EA HM Hc0).
  - exact (HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
             HE HG HP H1 H2 H3).
Qed.

(** r2 (g-residue        s4): the POST's ghost can be re-chosen along GHeq: a JM triple whose post holds at some
    Σ'' GH-equivalent to the post's ghost Σ' is a JM triple with that post at Σ'' (GH_move on the post) *)
Lemma JM_post_ghost : forall {A : Type} (act : @M St A) s (R : A -> St -> rts RT -> machine_state -> Prop) Σ ms,
  JM step nexit silent MR RT act s (fun a s' Σ' ms' => exists Σ'', GHeq Σ' Σ'' /\ R a s' Σ'' ms') Σ ms ->
  JM step nexit silent MR RT act s R Σ ms.
Proof.
  intros A act s R Σ ms H c HG. eapply J_mono; [exact (H c HG)|].
  intros a s' c' (Σ' & ms' & HG' & (Σ'' & (EA & HM) & HR)).
  exists Σ'', ms'. split; [exact (GH_move RT Σ' Σ'' ms' c' EA HM HG')| exact HR].
Qed.
End GzCallJB.

(** ** r3 (             ; g-residue's        finding,           s4   ): TWO links, [glpre] at the call's pre and
    [glpost] at its post, so a link can carry a quantity the call changes (the runtime CREDIT: g-residue's budget-indexed
    [glk k], malloc as [(glk k) (glk (k - mcost n))]).  ADDITIVE: r2's names are unchanged, and r2's call_contractJ IS
    call_contractJ2 at glpre = glpost = gl ([call_contractJ_as2], by conversion). *)
Section GzCallJ2.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Context {St ptr Cl : Type}.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variables glpre glpost : rts RT -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.

(** gz_post, and the POST link at the end ghost *)
Definition gz_postJ2 {A : Type} (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (c : Cl) (s : St) (m : mem) (lo : Z) (X K : list (Z * Z)) (O' : A -> list (ptr * Z))
    (R : A -> St -> mem -> word -> Prop) : A -> St -> rts RT -> machine_state -> Prop :=
  fun r s' Σ' ms' => gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R r s' ms'
                     /\ glpost Σ' c s' (ms_mem ms') (O' r) sp tp lo.

(** call_contract at JM with the PRE link at the call's ghost and the POST link in gz_postJ2 *)
Definition call_contractJ2 {A : Type} (pc stk : Z) (O : list (ptr * Z)) (act : @M St A) (X K : list (Z * Z))
    (O' : A -> list (ptr * Z)) (pre : Cl -> St -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop)
    (R : A -> St -> mem -> word -> Prop) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  env c s m O sp tp lo ->
  glpre Σ c s m O sp tp lo ->
  pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  JM step nexit silent MR RT act s (gz_postJ2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R)
    Σ (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz pc) fc None m (seg_rom psegs)).

Lemma gz_postJ2_split : forall {A : Type} ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K
    (O' : A -> list (ptr * Z)) R r s' Σ' ms',
  gz_postJ2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R r s' Σ' ms' ->
  gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R r s' ms'
  /\ glpost Σ' c s' (ms_mem ms') (O' r) sp tp lo.
Proof. intros. exact H. Qed.

(** the call at the walk's ghost: the pre link reached through envGJ at [glpre] (r2's envGJ, link := glpre) *)
Lemma call_contractJ2_eq : forall {A : Type} (pc stk : Z) (O : list (ptr * Z)) (act : @M St A) (X K : list (Z * Z))
    (O' : A -> list (ptr * Z)) pre R,
  call_contractJ2 pc stk O act X K O' pre R ->
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σg : rts RT),
  envGJ RT glpre Σg c s m O sp tp lo ->
  env c s m O sp tp lo ->
  pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  JM step nexit silent MR RT act s (gz_postJ2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R)
    Σg (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz pc) fc None m (seg_rom psegs)).
Proof.
  intros A pc stk O act X K O' pre R HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 F fc m c s lo Σg (Σ & HG & (EA & HM)) HE HP H1 H2 H3.
  eapply (JM_ghost step nexit silent MR RT act s _ Σg Σ).
  - intros c0 Hc0. exact (GH_move RT Σg Σ _ c0 EA HM Hc0).
  - exact (HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
             HE HG HP H1 H2 H3).
Qed.
End GzCallJ2.

(** r2's one-link contract IS the two-link one at glpre = glpost = gl *)
Lemma call_contractJ_as2 : forall step nexit silent MR RT {St ptr Cl : Type} env frame gl {A : Type} pc stk O
    (act : @M St A) X K (O' : A -> list (ptr * Z)) (pre : Cl -> St -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop) R,
  call_contractJ step nexit silent MR RT env frame gl pc stk O act X K O' pre R
  <-> call_contractJ2 step nexit silent MR RT env frame gl gl pc stk O act X K O' pre R.
Proof. intros. split; intros H; exact H. Qed.

(** ** r4 (             ,           catch 11        (b)): ADDITIVE.  call_contractJ2 with a CALLER-FRAME fact.
    call_contractJ2's pre sees c s m sp a0..a7 only, so a callee whose proof needs the caller's return address and
    frame pointer (the ASan unwinder reads the frame chain through s0:           's rgR asks, at ra =        ,
    [uw_chain USTACK_TOP m sp s0 []], i.e. [fp_stop sp s0]) cannot state it.  [call_contractJ2c] adds ONE premise,
    [cf ra sp s0 m], over the call's own ra / sp / s0 / memory.  Nothing else changes; every call_contractJ2 is a
    call_contractJ2c at any cf ([call_contractJ2_c]), so no existing text moves. *)
Section GzCallJ3.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Context {St ptr Cl : Type}.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variables glpre glpost : rts RT -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
(** the caller-frame fact: the call's return address, sp, s0 and memory *)
Variable cf : word -> word -> word -> mem -> Prop.

Definition call_contractJ2c {A : Type} (pc stk : Z) (O : list (ptr * Z)) (act : @M St A) (X K : list (Z * Z))
    (O' : A -> list (ptr * Z)) (pre : Cl -> St -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop)
    (R : A -> St -> mem -> word -> Prop) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  env c s m O sp tp lo ->
  glpre Σ c s m O sp tp lo ->
  pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  cf ra sp s0 m ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  JM step nexit silent MR RT act s
    (gz_postJ2 RT env frame glpost ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R)
    Σ (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz pc) fc None m (seg_rom psegs)).

(** every call_contractJ2 is a call_contractJ2c (the caller-frame fact unused) *)
Lemma call_contractJ2_c : forall {A : Type} (pc stk : Z) (O : list (ptr * Z)) (act : @M St A) (X K : list (Z * Z))
    (O' : A -> list (ptr * Z)) pre R,
  call_contractJ2 step nexit silent MR RT env frame glpre glpost pc stk O act X K O' pre R ->
  call_contractJ2c pc stk O act X K O' pre R.
Proof.
  intros A pc stk O act X K O' pre R HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 t3 t4 t5 t6 F fc m c s lo Σ HE HG HP _ H1 H2 H3.
  exact (HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
           HE HG HP H1 H2 H3).
Qed.

(** the call at the walk's ghost (call_contractJ2_eq's twin): the pre link through envGJ at glpre *)
Lemma call_contractJ2c_eq : forall {A : Type} (pc stk : Z) (O : list (ptr * Z)) (act : @M St A) (X K : list (Z * Z))
    (O' : A -> list (ptr * Z)) pre R,
  call_contractJ2c pc stk O act X K O' pre R ->
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σg : rts RT),
  envGJ RT glpre Σg c s m O sp tp lo ->
  env c s m O sp tp lo ->
  pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  cf ra sp s0 m ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  JM step nexit silent MR RT act s
    (gz_postJ2 RT env frame glpost ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R)
    Σg (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz pc) fc None m (seg_rom psegs)).
Proof.
  intros A pc stk O act X K O' pre R HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 F fc m c s lo Σg (Σ & HG & (EA & HM)) HE HP HCF H1 H2 H3.
  eapply (JM_ghost step nexit silent MR RT act s _ Σg Σ).
  - intros c0 Hc0. exact (GH_move RT Σg Σ _ c0 EA HM Hc0).
  - exact (HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
             HE HG HP HCF H1 H2 H3).
Qed.
End GzCallJ3.
