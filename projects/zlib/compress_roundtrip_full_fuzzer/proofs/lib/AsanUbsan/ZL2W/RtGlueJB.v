(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2W/RtGlueJB.v from ZL2W/RtGlueJ.v, stage md5                                  *)
(** * ZL2W.RtGlueJB — the generic glue G: an RT-level cps contract at the round-trip ASan image, with a pure-return model
      act, gives GzCallJB r3's two-link J contract (g-residue,           ;           s3, AX (a)   ).  NEW.

    The donors (c13's W5A walks: memset, deflate(), ...) are cps contracts at RtImageB that track the runtime state:
    from [ASTA RT Σ PMc (eq ms)] the run reaches [exists Σ', ASTA RT Σ' PMc (POSTMS Σ ms Σ')], for every model
    predicate [PMc] of their class (fdfs_only, or the V class) that is materialization-stable.  A callee whose model
    act is a pure return ([act s = Ret (Ok (aval, s))]: memset's mret, deflate's zc_dcall at AX) then has a J contract
    by ImplJAProofs' J_path, with
    - [PMc := "every mm that MR-relates the entry config's model MR-relates this one"], which carries MR across the
      run (the class must accept it: [MR_cl]; materialization by [MR_mat]);
    - the J ghost read off the cps post's [Σ'] (GH is ASTA at [fun _ => True]), so the ghost link at the post (GLT)
      is the bridge's, at the post's own runtime state;
    - two per-callee BRIDGES, the only callee-specific work: [BPRE] (the call's pre, env and pre link give the
      donor's pre at Σ and the entry state) and [BPOST] (the donor's post gives gz_postJ2 at Σ', i.e. gz_post and
      the post link).
    The links are any pair (at AX: RtEnvBXLawsJK.glk k R and glk (k - cost) R, RtEnvBXLawsJK.glk_step for the
    budget).  An act with nodes (read's NRead, the allocators' g_malloc_s) is not this lemma's: J_node / MALLJ. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Exec ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.Frame ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes
  Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.GzCallJB.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation wz := (Z_to_bv 64).

Section GlueJ.
(** the J instance *)
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Context {St ptr Cl : Type}.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variables glpre glpost : rts RT -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.

(** the donors' model-predicate class, and MR's membership: the predicate "MR-related to every mm the entry model
    is" is in it, and MR is closed under materialization *)
Variable PMcl : (Model -> Prop) -> Prop.
Hypothesis MR_cl : forall mo0, PMcl (fun mo => forall mm, MR mm mo0 -> MR mm mo).
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.

Lemma MR_from_ms : forall mo0, mat_stable (fun mo => forall mm, MR mm mo0 -> MR mm mo).
Proof. intros mo0 mo mo' Hs H mm Hm. exact (MR_mat mm mo mo' (H mm Hm) Hs). Qed.

(** the callee *)
Variable A : Type.
Variables (pc stk : Z) (O : list (ptr * Z)) (act : @M St A) (X K : list (Z * Z)) (O' : A -> list (ptr * Z)).
Variable pre : Cl -> St -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop.
Variable R : A -> St -> mem -> word -> Prop.
(** its model act returns [aval] and keeps the state *)
Variable aval : A.
Hypothesis ACT : forall s, act s = Ret (Ok (aval, s)).

(** the donor: a cps contract at the entry state, the runtime state tracked *)
Variable SPRE : rts RT -> machine_state -> Prop.
Variable POSTMS : rts RT -> machine_state -> rts RT -> machine_state -> Prop.
Hypothesis SRC : forall (Σ : rts RT) (PMc : Model -> Prop) (ms : machine_state),
  PMcl PMc -> mat_stable PMc -> SPRE Σ ms ->
  cps psegs (ASTA RT Σ PMc (eq ms)) (fun c => exists Σ' : rts RT, ASTA RT Σ' PMc (POSTMS Σ ms Σ') c).

Local Notation ent ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m :=
  (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (wz pc) fc None m (seg_rom psegs)).

(** the two bridges *)
Hypothesis BPRE : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  env c s m O sp tp lo -> glpre Σ c s m O sp tp lo -> pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  SPRE Σ (ent ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).

Hypothesis BPOST : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ Σ' : rts RT) (ms' : machine_state),
  env c s m O sp tp lo -> glpre Σ c s m O sp tp lo -> pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  POSTMS Σ (ent ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m) Σ' ms' ->
  gz_postJ2 RT env frame glpost ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R aval s Σ' ms'.

(** ** G *)
Theorem glueJ_ret : call_contractJ2 step nexit silent MR RT env frame glpre glpost pc stk O act X K O' pre R.
Proof.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
    HE HG HP H1 H2 H3.
  set (ms := ent ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).
  intros cf HGH.
  set (P0 := fun mo => forall mm, MR mm (cfg_model cf) -> MR mm mo).
  assert (HA : ASTA RT Σ P0 (eq ms) cf).
  { unfold GH, ASTA, AST in HGH |- *. destruct HGH as (M1 & M2 & (M3 & _) & M4).
    split; [exact M1|]. split; [exact M2|]. split; [split; [exact M3| intros mm Hm; exact Hm]| exact M4]. }
  pose proof (SRC Σ P0 ms (MR_cl (cfg_model cf)) (MR_from_ms (cfg_model cf))
                (BPRE ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                   c s lo Σ HE HG HP H1 H2 H3)) as HC.
  apply (J_path psegs step nexit silent MR (St := St) A act s _
           (fun c' => exists Σ' : rts RT, ASTA RT Σ' P0 (POSTMS Σ ms Σ') c') cf).
  - intros T c0 Hc0 Hk. subst c0. exact (HC T cf HA Hk).
  - intros mm _. rewrite ACT. exact I.
  - intros c' mm (Σ' & HA') HMR. exists aval, s, mm.
    unfold ASTA, AST in HA'. destruct HA' as (M1 & M2 & (M3 & HP0) & M4).
    split; [rewrite ACT; cbn [tpath]; split; [reflexivity| split; reflexivity]|].
    split; [exact (HP0 mm HMR)|].
    exists Σ', (restrict (HID (rt_allow RT Σ') (cfg_model c')) (cfg_ms c')).
    split.
    + unfold GH, ASTA, AST. split; [exact M1|]. split; [reflexivity|]. split; [split; [exact M3| exact I]| exact M4].
    + exact (BPOST ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
               c s lo Σ Σ' _ HE HG HP H1 H2 H3 M2).
Qed.

(** ** G at an EVT donor (memset's interceptor, deflate()'s top: pure machine steps, the runtime state unchanged):
    ImplJAProofs' JM_evt, then JM_ret; the ghost stays at the call's [Σ], and BPOSTE gives the post at it.  No class
    on the model predicate: JM_evt carries MR by materialization ([MR_mat]) and ARTM by RT_iface's mat-stability. *)
Hypothesis ARTM_ms : forall Σ, mat_stable (ARTM RT Σ).
Variable SPREE : machine_state -> Prop.
Variable POSTE : machine_state -> machine_state -> Prop.
Hypothesis SRCE : forall ms, SPREE ms -> evt psegs (POSTE ms) ms.

Hypothesis BPREE : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  env c s m O sp tp lo -> glpre Σ c s m O sp tp lo -> pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  SPREE (ent ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).

Hypothesis BPOSTE : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT) (ms' : machine_state),
  env c s m O sp tp lo -> glpre Σ c s m O sp tp lo -> pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  POSTE (ent ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m) ms' ->
  gz_postJ2 RT env frame glpost ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R aval s Σ ms'.

Theorem glueJ_evt : call_contractJ2 step nexit silent MR RT env frame glpre glpost pc stk O act X K O' pre R.
Proof.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
    HE HG HP H1 H2 H3.
  set (ms := ent ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).
  apply (@JM_evt step nexit silent MR RT St ARTM_ms MR_mat A act s _ (POSTE ms) Σ ms
           (SRCE ms (BPREE ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                       F fc m c s lo Σ HE HG HP H1 H2 H3))).
  intros ms' HP'.
  assert (EA : act s = ubsan_halts.Spec.Monad.mret aval s) by (rewrite ACT; reflexivity).
  pose proof (@JM_ret step nexit silent MR RT St A aval s
                (gz_postJ2 RT env frame glpost ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R) Σ ms'
                (BPOSTE ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                   F fc m c s lo Σ ms' HE HG HP H1 H2 H3 HP')) as HJ.
  unfold JM, J in HJ |- *. rewrite EA. exact HJ.
Qed.

(** ** G at an evt donor, the bridge done INSIDE the evt (the per-callee lemma proves the evt to the J post itself),
    and the post's ghost re-chosen along GHeq (GzCallJB's JM_post_ghost): so the bridge may use the env-law
    companions, which give the link at a GH-equivalent ghost *)
Hypothesis SRCJ : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  env c s m O sp tp lo -> glpre Σ c s m O sp tp lo -> pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  evt psegs (fun ms' => exists Σ'', GzCallJB.GHeq RT Σ Σ''
                         /\ gz_postJ2 RT env frame glpost ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R
                              aval s Σ'' ms')
    (ent ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).

Theorem glueJ_evtJ : call_contractJ2 step nexit silent MR RT env frame glpre glpost pc stk O act X K O' pre R.
Proof using step nexit silent MR RT St ptr Cl env frame glpre glpost MR_mat A pc stk O act X K O' pre R aval ACT ARTM_ms SRCJ.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
    HE HG HP H1 H2 H3.
  apply GzCallJB.JM_post_ghost.
  apply (@JM_evt step nexit silent MR RT St ARTM_ms MR_mat A act s _ _ Σ _
           (SRCJ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F fc m c s lo Σ HE HG HP H1 H2 H3)).
  intros ms' HP'.
  assert (EA : act s = ubsan_halts.Spec.Monad.mret aval s) by (rewrite ACT; reflexivity).
  pose proof (@JM_ret step nexit silent MR RT St A aval s
                (fun a s' Σ' ms'' => exists Σ'', GzCallJB.GHeq RT Σ' Σ''
                   /\ gz_postJ2 RT env frame glpost ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R
                        a s' Σ'' ms'') Σ ms' HP') as HJ.
  unfold JM, J in HJ |- *. rewrite EA. exact HJ.
Qed.
End GlueJ.
