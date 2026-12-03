(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtJzcallT — the window malloc at J in P-form.  NEW.
    [JM_zcallDT]: RtInflJd.JM_zcallD over RtJMcpsP.JM_cpsP (the package [mr_pcl] in place of the closure premise):
    the prefix reaches Zg_zcallDwT.zcall_atD_wT (it carries the ARTM transfer from the JM's start state to malloc's
    entry state), malloc runs by the chain core MALLCHW, and the continuation from the post-malloc state Σ2 to the
    end state carries the ARTM transfer from Σ2 (the end of malloc's own J step). *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.ShapeAlg OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Exec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.ITree OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Nodes OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.RzCPS OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Ceiling.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocCoreJch.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocCoreJchw.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_unwind_chain.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_zcallD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_zcallDw.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Zg_zcallDwT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtJMcpsP.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtImageA.
Local Notation asegs := RtImageA.rta_psegs.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).

Section JZCALLT.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis MR_P : mr_pcl vmgrow_stable MR RT.
(** the malloc core at J under an ASan chain *)
Hypothesis MALLCHW : malloc_coreJchw step nexit silent MR RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_malloc_k.

(** the split's state AT malloc's entry, the start state's ARTM transfer included *)
Definition zat_stDT (n : Z) (Qc : rts RT -> (Model -> Prop) -> Z -> config -> Prop) (Σ0 Σ : rts RT) (ms1 : machine_state)
    : Prop :=
  (forall mo, ARTM RT Σ0 mo -> ARTM RT Σ mo) /\
  exists (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    ms1 = entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_malloc m
    /\ 1 <= n <= 2 ^ 30 /\ a0 = Z_to_bv 64 n /\ tp = Z_to_bv 64 TP_A
    /\ Z.of_nat (length (rt_live RT Σ)) < LIVE_MAX /\ mcost n <= rt_credit RT Σ
    /\ ART RT Σ m /\ mem_inv asegs m /\ call_ok RT Σ m sp lo /\ unwind_chw m (stack_top_of (rt_sp0 RT Σ)) ra s0 sp
    /\ (forall (PMc' : Model -> Prop) (p : Z) (Σ2 : rts RT), vmgrow_stable PMc' -> mat_stable PMc' ->
          cps asegs (malloc_post_atDs RT Σ Σ2 PMc' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc n lo m p)
            (Qc Σ2 PMc' p)).

(** the window malloc at J: a prefix that reaches [zcall_atD_wT] for every V-class PMc, then malloc by the chain core,
    then the continuation from the post-malloc state to [POSTF p] with the ARTM transfer from that state *)
Theorem JM_zcallDT : forall (n : Z) (st : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) (Σ : rts RT) (ms : machine_state)
    (Qc : rts RT -> (Model -> Prop) -> Z -> config -> Prop) (POSTF : Z -> rts RT -> machine_state -> Prop),
  (forall PMc, vmgrow_stable PMc -> mat_stable PMc -> cps asegs (ASTA RT Σ PMc (eq ms)) (zcall_atD_wT RT Σ PMc n Qc)) ->
  (forall Σ2 PMc p c, Qc Σ2 PMc p c ->
     exists Σ', ASTA RT Σ' PMc (POSTF p Σ') c /\ (forall mo, ARTM RT Σ2 mo -> ARTM RT Σ' mo)) ->
  JM step nexit silent MR RT (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.zcalloc_sA n) st
    (fun r st' Σ' ms' => exists p : Z, r = Some (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.bA p, p) /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.ps_so st' = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.ps_so st /\ POSTF p Σ' ms')
    Σ ms.
Proof using CE__ AR__ step nexit silent MR RT MR_mat MR_P MALLCHW.
  intros n st Σ ms Qc POSTF SPL QPOST.
  apply (JM_cpsP step nexit silent MR RT (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) vmgrow_stable MR_P MR_mat _ _ _ Σ ms (zat_stDT n Qc Σ)
           (fun _ => True)).
  - intros PMc FD MS. eapply cps_conseq; [exact (SPL PMc FD MS)| intros c H; exact H|].
    intros c (Σc & ra & sp & gp & tp & t0 & t1 & t2 & s0 & s1 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5
      & s6 & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & lo & T0 & HA & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8
      & H9 & HK).
    exists Σc. split; [| exact I].
    eapply ASTA_conseq; [exact HA|]. intros ms1 <-.
    split; [exact T0|].
    exists ra, sp, gp, tp, t0, t1, t2, s0, s1, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4,
      t5, t6, F, fc, m, lo.
    split; [reflexivity|]. do 9 (split; [assumption|]). exact HK.
  - intros Σc ms1 (T0 & _) _. exact T0.
  - intros Σc ms1 HP _.
    destruct HP as (_ & ra & sp & gp & tp & t0 & t1 & t2 & s0 & s1 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5
      & s6 & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & lo & -> & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9
      & HK).
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.zcalloc_sA, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.g_malloc_sA.
    eapply (JM_bind step nexit silent MR RT).
    { exact (MALLCHW Σc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st n lo
               H1 H2 H3 H4 H5 H6 H7 H8 H9). }
    intros p st2 Σ2 ms2 (m2 & RS & AFT & PRES & WR & ACC & LV & FR & SP & VS & CR & P0 & P16 & PT & SO).
    apply (JM_cpsP step nexit silent MR RT (St := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prog.PState) vmgrow_stable MR_P MR_mat _ _ _ Σ2 ms2 (POSTF p)
             (fun Σ' => forall mo, ARTM RT Σ2 mo -> ARTM RT Σ' mo)).
    + intros PMc FD MS. eapply cps_conseq; [exact (HK PMc p Σ2 FD MS)| |].
      * intros c Hc.
        split; [eapply ASTA_conseq; [exact Hc|]; intros ms0 <-; exists m2; split; [exact RS|]; split; [exact AFT|];
                split; [exact PRES|]; split; [exact WR| exact ACC]|].
        split; [exact LV|]. split; [exact FR|]. split; [exact SP|]. split; [exact VS|]. split; [exact CR|].
        split; [exact P0|]. split; [exact P16| exact PT].
      * intros c Hc. exact (QPOST Σ2 PMc p c Hc).
    + intros Σ' ms' _ TR. exact TR.
    + intros Σ' ms' HP _. apply JM_ret. exists p. split; [reflexivity|]. split; [exact SO| exact HP].
Qed.
End JZCALLT.
