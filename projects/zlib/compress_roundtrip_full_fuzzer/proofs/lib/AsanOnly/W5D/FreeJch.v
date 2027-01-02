(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5D.FreeJch —                         (FUZZJ A1): the FREEC slot in the CHAIN form (W5D/FreeCoreJch.free_coreJch)
      at RTB_LD L and closed at RTBA r4.  NEW.        's W5D/MallocJch for free.
    The four steps are W5D/FreeJA.freec_rtbld, W5D/FreeJC.freec_closed, W5D/FreeJRtba.freec_RTBA and
    W5D/FreeJClosed.freec_RTBA_closed, word for word, except that the chain premise [unwind_ch m ra s0 sp] is passed to
    FreeJA.rtbLD_freeK directly (which already takes the chain), where freec_rtbld passes [unwind_ok_ch .. UW]:
    - [freec_rtbld_ch]: under FreeJA's two premises (the free's K contract FKA, the model path FMP);
    - [freec_closed_ch]: FMP closed by FreeJC.fmp_r6 at a layout predicate with the two reservation fields;
    - [freec_RTBA_ch]: at FreeJRtba.lay_pred (RTB_LD lay_pred IS RtbArA r4's RTBA by conversion);
    - [freec_RTBA_closed_ch]: FKA from RT_freeKA.free_KA_of_pass at RT_drainPok.free_pass_closed: NO premise. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Frame ubsan_halts.Lib.Exec
  Asan.Lib.RzCPS ubsan_halts.Lib.MState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode ubsan_halts.Lib.Ceiling Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmkeep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_fsbmiss.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_fsbrun.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_freeKdef.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_freeKA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_drainPok.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_drainPokP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_freeKdefP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.JInstSP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RTB_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RTB_carry.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RTB_free.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.JInstS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.MallocCoreJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.FreeCoreJch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.FreeJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.FreeJC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.RtbArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.FreeJRtba.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtPairSim Asan.ZL2.RtPairA
  Asan.ZL2.RtPairMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2.RtMSpecAProgFree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
Local Notation asegs := RtImageA.rta_psegs.
Local Notation mem := (word -> option byte).
Local Notation St := Prog.PState.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Open Scope Z_scope.

Section WrapCh.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}.
Hypothesis FKAP : free_contractKAP.
Variable L : layoutA -> Prop.

(** FreeJA's model path (FreeJA.Wrap's FMP, the same text) *)
Hypothesis FMP : forall (S S' : rtsA) (mo0 mo' mm : Model) (st : St) (a : Z),
  L (lay S) -> MRSp mm mo0 -> ARTM_A S mo0 -> ARTM_A S' mo' -> lay S' = lay S -> vm_keep_star mo0 mo' -> rt_wf S ->
  rt_wf S' -> incl (rt_maps S') (rt_maps S) ->
  exists mm', tpath nstep_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_free_k a st)
    mm [] (Ok (tt, st)) mm' /\ MRSp mm' mo'.

(** FreeJA.freec_rtbld, the chain passed directly *)
Theorem freec_rtbld_ch : free_coreJch nstep_ok nexit mem_node MRSp (RTB_LD L) Prog.ps_so
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_free_k.
Proof.
  intros [S g] ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st a n lo
    Hin Ha0 Htp HART MI CALL UW c HG.
  set (mo0 := cfg_model c).
  pose proof HG as (_ & _ & (ARTM0 & _) & _).
  pose proof HART as (HB & HL & HD).
  pose proof HB as (HA & _).
  pose proof (ART_wf S m HA) as W0.
  eapply J_path.
  - eapply cps_conseq.
    + exact (rtbLD_freeKP FKAP L S g (vm_keep_star mo0) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
               s9 s10 s11 t3 t4 t5 t6 F fc m a n lo (vks_stable mo0) (vks_mat mo0)
               Hin Ha0 Htp HART MI CALL UW).
    + intros c1 <-. destruct HG as (G1 & G2 & (G3 & _) & G4).
      split; [exact G1|]. split; [exact G2|]. split; [split; [exact G3| exact (vks_refl mo0)]| exact G4].
    + intros c1 H1. exact H1.
  - intros mm _. apply fa_silent. exact
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2.RtMSpecAProgFree.mtree_free_k a st).
  - intros c' mm (S' & v & HAS & Hlive & EL & Hcr & INC) HM.
    pose proof HAS as ((AW & MIv & _) & PM & (ARTM' & VK) & HZ).
    destruct (rtbf_lay_fields S S' g EL) as (EF & ES & EV).
    pose proof PM as (m'0 & _ & ((HB' & _ & _) & _ & _) & _).
    pose proof HB' as (HA'0 & _).
    pose proof (ART_wf S' m'0 HA'0) as W1.
    destruct (FMP S S' mo0 (cfg_model c') mm st a HL HM ARTM0 ARTM' EL VK W0 W1 INC) as (mm' & HP & HM').
    exists tt, st, mm'. split; [exact HP|]. split; [exact HM'|].
    exists (S', g), (restrict (HID (rt_allow (RTB_LD L) (S', g)) (cfg_model c')) (cfg_ms c')).
    split.
    + destruct HAS as (A1 & _ & _ & A4). split; [exact A1|]. split; [reflexivity|]. split; [split; [exact ARTM'| exact I]| exact A4].
    + destruct PM as (m' & RET & AFT & PRES). exists v, m'.
      split; [exact RET|]. split; [exact AFT|]. split; [exact PRES|].
      split; [exact Hlive|]. split; [exact EF|]. split; [exact ES|]. split; [exact EV|]. split; [exact Hcr| reflexivity].
Qed.
End WrapCh.

Section ClosedCh.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}.
Variable L : layoutA -> Prop.
Hypothesis LR : forall l, L l -> l_SB l =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_rb /\ l_PAB l =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_pab.
Hypothesis KB : forall (S S' : rtsA) (mo mo' : Model), ARTM_A S mo -> ARTM_A S' mo' -> lay S' = lay S ->
    kb_thp (m_kernel mo') = kb_thp (m_kernel mo).

(** FreeJC.freec_closed in the chain form *)
Theorem freec_closed_ch : free_contractKAP ->
  free_coreJch nstep_ok nexit mem_node MRSp (RTB_LD L) Prog.ps_so
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_free_k.
Proof using LR KB.
  intros FKAP. exact (freec_rtbld_ch FKAP L (fmp_r6 L LR KB)).
Qed.
End ClosedCh.

Section InstCh.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}
  {LAY : layoutA}.

(** FreeJRtba.freec_RTBA in the chain form *)
Theorem freec_RTBA_ch : free_contractKAP -> (forall (S S' : rtsA) (mo mo' : Model), ARTM_A S mo -> ARTM_A S' mo' -> lay S' = lay S ->
    kb_thp (m_kernel mo') = kb_thp (m_kernel mo)) ->
  free_coreJch nstep_ok nexit mem_node MRSp (@RTBA CE__ AR__ LAY) Prog.ps_so
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_free_k.
Proof. intros FKAP KB. exact (freec_closed_ch _ (lay_pred_LR (LAY := LAY)) KB FKAP). Qed.

(** FreeJClosed.freec_RTBA_closed in the chain form: NO premise *)
Theorem freec_RTBA_closed_ch : (forall (S S' : rtsA) (mo mo' : Model), ARTM_A S mo -> ARTM_A S' mo' -> lay S' = lay S ->
    kb_thp (m_kernel mo') = kb_thp (m_kernel mo)) ->
  free_coreJch nstep_ok nexit mem_node MRSp (@RTBA CE__ AR__ LAY) Prog.ps_so
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.a_free_k.
Proof. intros KB. exact (freec_RTBA_ch free_contractKAP_ok KB). Qed.
End InstCh.
