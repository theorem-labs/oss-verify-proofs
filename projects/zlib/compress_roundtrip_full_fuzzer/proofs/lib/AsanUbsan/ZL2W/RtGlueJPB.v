(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * The P-form of the generic glue's return lemma glueJ_ret, for a J relation [MR] that the donors' model-predicate
      class does not contain.  NEW.

    The same statement (call_contractJ2 of the callee), with the package [mr_pcl] in the place of the closure premise,
    and ONE premise more, LAST: [SRCT], ARTM transfer from the donor's start state to every end state its post allows.
    The other premises are glueJ_ret's, in its order. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtJMcpsPB.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation wz := (Z_to_bv 64).

Section GlueJP.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Context {St ptr Cl : Type}.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variables glpre glpost : rts RT -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.

Variable PMcl : (Model -> Prop) -> Prop.
Hypothesis MR_P : mr_pcl PMcl MR RT.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.

Variable A : Type.
Variables (pc stk : Z) (O : list (ptr * Z)) (act : @M St A) (X K : list (Z * Z)) (O' : A -> list (ptr * Z)).
Variable pre : Cl -> St -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop.
Variable R : A -> St -> mem -> word -> Prop.
Variable aval : A.
Hypothesis ACT : forall s, act s = Ret (Ok (aval, s)).

Variable SPRE : rts RT -> machine_state -> Prop.
Variable POSTMS : rts RT -> machine_state -> rts RT -> machine_state -> Prop.
Hypothesis SRC : forall (Σ : rts RT) (PMc : Model -> Prop) (ms : machine_state),
  PMcl PMc -> mat_stable PMc -> SPRE Σ ms ->
  cps psegs (ASTA RT Σ PMc (eq ms)) (fun c => exists Σ' : rts RT, ASTA RT Σ' PMc (POSTMS Σ ms Σ') c).

Local Notation ent ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m :=
  (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (wz pc) fc None m (seg_rom psegs)).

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

(** the donor's ARTM transfer *)
Hypothesis SRCT : forall (Σ : rts RT) (ms : machine_state) (Σ' : rts RT) (ms' : machine_state),
  SPRE Σ ms -> POSTMS Σ ms Σ' ms' -> forall mo, ARTM RT Σ mo -> ARTM RT Σ' mo.

Theorem glueJ_retP : call_contractJ2 step nexit silent MR RT env frame glpre glpost pc stk O act X K O' pre R.
Proof using ACT BPOST BPRE MR_P MR_mat SRC SRCT.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
    HE HG HP H1 H2 H3.
  set (ms := ent ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).
  intros cf HGH.
  pose proof MR_P as (MB & MB_cl & MB_mat & MR_MB & MR_gh).
  set (P0 := fun mo => forall mm, MR mm (cfg_model cf) -> MB mm mo).
  assert (HMS : mat_stable P0) by (intros mo mo' Hs H mm Hm; exact (MB_mat mm mo mo' (H mm Hm) Hs)).
  assert (HA : ASTA RT Σ P0 (eq ms) cf).
  { unfold GH, ASTA, AST in HGH |- *. destruct HGH as (M1 & M2 & (M3 & _) & M4).
    split; [exact M1|]. split; [exact M2|]. split; [split; [exact M3| intros mm Hm; exact (MR_MB mm _ Hm)]| exact M4]. }
  assert (A0 : ARTM RT Σ (cfg_model cf)).
  { unfold GH, ASTA, AST in HGH. destruct HGH as (_ & _ & (M3 & _) & _). exact M3. }
  pose proof (BPRE ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                c s lo Σ HE HG HP H1 H2 H3) as HSP.
  pose proof (SRC Σ P0 ms (MB_cl (cfg_model cf)) HMS HSP) as HC.
  apply (J_path psegs step nexit silent MR (St := St) A act s _
           (fun c' => exists Σ' : rts RT, ASTA RT Σ' P0 (POSTMS Σ ms Σ') c') cf).
  - intros T c0 Hc0 Hk. subst c0. exact (HC T cf HA Hk).
  - intros mm _. rewrite ACT. exact I.
  - intros c' mm (Σ' & HA') HMR. exists aval, s, mm.
    unfold ASTA, AST in HA'. destruct HA' as (M1 & M2 & (M3 & HP0) & M4).
    split; [rewrite ACT; cbn [tpath]; split; [reflexivity| split; reflexivity]|].
    split; [exact (MR_gh mm (cfg_model cf) (cfg_model c') Σ Σ' HMR (HP0 mm HMR) A0 M3 (SRCT Σ ms Σ' _ HSP M2))|].
    exists Σ', (restrict (HID (rt_allow RT Σ') (cfg_model c')) (cfg_ms c')).
    split.
    + unfold GH, ASTA, AST. split; [exact M1|]. split; [reflexivity|]. split; [split; [exact M3| exact I]| exact M4].
    + exact (BPOST ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
               c s lo Σ Σ' _ HE HG HP H1 H2 H3 M2).
Qed.
End GlueJP.
