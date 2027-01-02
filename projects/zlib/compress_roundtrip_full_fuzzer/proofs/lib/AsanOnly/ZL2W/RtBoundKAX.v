(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtBoundKAX — FUZZJ (A1): the bound callee's K spec at AX (            ,           ;           s3).  NEW.
    [rta_bound_AXJK]: RtM2DefsJK.rta_bound_specJK at the AX instance (env := envAX, frame := frameAX, the link
    RtEnvAXLawsJK2.glk2, z := RtMSpecA.rzc_specA), generic in the AX runtime fields like               's RtDeflAXJK.
    The callee is compressBound (       ), a leaf: the walk is RtCBoundW.compressBound_proofW (0 <= n <= 2^28, memory
    unchanged), lifted by ImplJAProofs' JM_evt and JM_ret (RtGlueJ.glueJ_evt's route, inlined): the runtime state
    and the memory are unchanged, so env, frame and keeps hold as they were, and the post link is the pre link at the
    lower floor (glk2_mono; the instance's cost is >= 0).  Its result is the model's bound by
    ZRepro.zr_compress_bound_agrees. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Exec ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.Frame ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes
  Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.D5Compress2 Core.ZRepro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  Core.ZL2W.RtM2Defs AsanOnly.ZL2W.RtM2DefsA AsanOnly.ZL2W.GzCallJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.ZL2W.RtEnvAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtEnvAXLawsJK
  AsanOnly.ZL2W.RtEnvAXLawsJK2 AsanOnly.ZL2W.RtM2DefsJK AsanOnly.ZL2W.RtCBoundW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.Lib.Fcsr0.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section BoundKAX.
Context {CE__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Ceiling.Ceiling} {AR__ :
  RtMSpecA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Variable rt_slot5 : rts RT -> Z -> Prop.
Variable rt_cstatic : Z -> Prop.
Variable rt_flag5 : rts RT -> Z -> Z.
Variable rt_allowB : rts RT -> Prop.
Local Notation ARTr := (ART RT).
Local Notation livr := (rt_live RT).
Local Notation frr := (rt_frames RT).
Local Notation sp0r := (rt_sp0 RT).
Local Notation ceilr := (rt_ceil RT).
Local Notation St := Prog.PState.
Local Notation env := (envAX (St := St) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr
  (rts RT) ARTr livr frr sp0r ceilr rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glkF := (RtEnvAXLawsJK2.glk2 (St := St) RT
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr ARTr livr frr sp0r ceilr rt_slot5
  rt_cstatic rt_flag5
                          rt_allowB).
Variables (cu : list Z -> Z -> Z * list Z * Z) (u2win : list Z -> Z -> bool).
Local Notation z := (RtMSpecA.rzc_specA cu u2win).
Variable cstk : rt_callee -> Z.
Variable cost_bd : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr * Z) -> Z -> Z.

(** the instance facts: JM_evt's two (RT_iface's mat-stability of ARTM; MR closed under materialization), and the
    bound's cost table is nonnegative *)
Hypothesis ARTM_ms : forall Σ, mat_stable (ARTM RT Σ).
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis COSTB : forall O len, 0 <= cost_bd O len.

Theorem rta_bound_AXJK :
  @RtM2DefsJK.rta_bound_specJK step nexit silent MR RT St
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr rcX z
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr env (frameAX (St := St)) cstk glkF
    cost_bd.
Proof.
  intros kcr rrm O len Hc Hlen.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
    HE HG HP H1 H2 H3.
  cbv beta in HP.
  pose proof HE as (Σ0 & _ & MI & _).
  assert (Hn : 0 <= len <= 2 ^ 28) by (clear - Hlen; lia).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtCBoundW.compressBound_proofW ra
    sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 F (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.Lib.Fcsr0.mkFc fc H3) m len
                  Hn HP MI) as EV.
  apply (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.ImplJAProofs.JM_evt step nexit silent MR
    RT St ARTM_ms MR_mat unit (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.mret tt)
    s _ _ Σ _ EV).
  intros ms' (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & EMS & EA0).
  apply (@JM_ret step nexit silent MR RT St unit tt s _ Σ ms').
  split.
  - exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F, fc, m.
    split; [rewrite EMS; reflexivity|].
    split; [exact H3|].
    split; [exact HE|].
    split.
    { split; [intros a _ _ _; split; [reflexivity| exact (fun H => H)]| intros; assumption]. }
    split; [intros x _; split; [reflexivity| exact (fun H => H)]|].
    change (zc_bound z len) with
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.D5Compress2.rt_cbound len).
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.D5Compress2.rt_cbound.
    rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZRepro.zr_compress_bound_agrees.
    split; [rewrite EA0; reflexivity|].
    rewrite !Z.shiftr_div_pow2 by lia. clear - Hn.
    change (2 ^ 12) with 4096. change (2 ^ 14) with 16384. change (2 ^ 25) with 33554432.
    Z.div_mod_to_equations. repeat split; lia.
  - rewrite EMS. cbn [ms_mem].
    pose proof (COSTB O len) as C0.
    eapply RtEnvAXLawsJK2.glk2_mono; [| | exact HG]; lia.
Qed.

End BoundKAX.
