(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtJzcallVTB — the window allocation at the harness allocator, at J in P-form.  NEW.
    [JM_zcallVT]: RtInflJGB.JM_zcallV over RtJMcpsPB.JM_cpsP (the package [mr_pcl] in place of the closure premise):
    the prefix reaches Zg_zcallAT.zcall_atT (it carries the ARTM transfer from the JM's start state to the allocator's
    entry state), rt_zalloc runs by RtZallocJB.rtzallocJ over the malloc core MALLC, the window pick follows, and the
    continuation from the post-malloc state Σ2 to the end state carries the ARTM transfer from Σ2. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Exec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ITree OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Nodes OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Mem OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Ceiling.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJAProofs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJ.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_unwind_chain.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_zcallA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_zcallAT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtJMcpsPB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtImageB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.U_rt_zalloc OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.UB_rt_alloc.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtZallocJB.
Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.
Module PRG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.
Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Local Notation asegs := RtImageB.rtb_psegs.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).

Section JZCALLVT.
Context {CE__ : Ceiling} {AR__ : RMSA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis MR_P : mr_pcl vmgrow_stable MR RT.
(** the allocator's malloc return address is a malloc return of the runtime *)
Hypothesis RAZ : In 0x85474 ALLOC_RAS.
(** the malloc core at J *)
Hypothesis MALLC : malloc_coreJ step nexit silent MR RT PRG.ps_so RMSA.a_malloc_k.

(** the split's state AT the allocator's entry, the start state's ARTM transfer included *)
Definition zat_stVT (n : Z) (Qc : rts RT -> (Model -> Prop) -> Z -> config -> Prop) (Σ0 Σ : rts RT) (ms1 : machine_state)
    : Prop :=
  (forall mo, ARTM RT Σ0 mo -> ARTM RT Σ mo) /\
  exists (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    ms1 = entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
                   RtImageB.rtb_zalloc_entry m
    /\ 1 <= n <= 0x8000000 /\ U_rt_zalloc.rt_zalloc_n a1 a2 = n /\ tp = Z_to_bv 64 0x5fd150
    /\ Z.of_nat (length (rt_live RT Σ)) < LIVE_MAX /\ mcost n <= rt_credit RT Σ
    /\ ART RT Σ m /\ mem_inv asegs m /\ call_ok RT Σ m sp lo /\ lo + RT_STACK + 16 <= bv_unsigned sp
    /\ bv_unsigned s0 < bv_unsigned sp - 16
    /\ (forall (PMc' : Model -> Prop) (p : Z) (Σ2 : rts RT), vmgrow_stable PMc' -> mat_stable PMc' ->
          cps asegs (malloc_post_ats RT Σ Σ2 PMc' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc n lo m p)
            (Qc Σ2 PMc' p)).

(** the window allocation at J: a prefix that reaches [zcall_atT] for every V-class PMc, then rt_zalloc by the
    malloc core, the window pick, then the continuation from the post-malloc state to [POSTF p] with the ARTM
    transfer from that state *)
Theorem JM_zcallVT : forall {B : Type} (k : RMSp.gptr -> list Z -> B) (bs : list Z) (n : Z) (st : PRG.PState)
    (Σ : rts RT) (ms : machine_state)
    (Qc : rts RT -> (Model -> Prop) -> Z -> config -> Prop) (POSTF : Z -> rts RT -> machine_state -> Prop),
  (forall PMc, vmgrow_stable PMc -> mat_stable PMc -> cps asegs (ASTA RT Σ PMc (eq ms)) (zcall_atT RT Σ PMc n Qc)) ->
  (forall Σ2 PMc p c, Qc Σ2 PMc p c ->
     exists Σ', ASTA RT Σ' PMc (POSTF p Σ') c /\ (forall mo, ARTM RT Σ2 mo -> ARTM RT Σ' mo)) ->
  JM step nexit silent MR RT (St := PRG.PState)
    (SM.mbind (RMSA.zalloc_sA n) (fun q => SM.mbind (@SM.mpick PRG.PState n) (fun wj => SM.mret (k q wj)))) st
    (fun r st' Σ' ms' => exists p : Z, r = k (RMSA.bA p, p) (SM.fit n bs) /\ PRG.ps_so st' = PRG.ps_so st /\ POSTF p Σ' ms')
    Σ ms.
Proof using CE__ AR__ step nexit silent MR RT AF MR_mat MR_P RAZ MALLC.
  intros B k bs n st Σ ms Qc POSTF SPL QPOST.
  apply (JM_cpsP step nexit silent MR RT (St := PRG.PState) vmgrow_stable MR_P MR_mat _ _ _ Σ ms (zat_stVT n Qc Σ)
           (fun _ => True)).
  - intros PMc FD MS. eapply cps_conseq; [exact (SPL PMc FD MS)| intros c H; exact H|].
    intros c (Σc & ra & sp & gp & tp & t0 & t1 & t2 & s0 & s1 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5
      & s6 & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & lo & T0 & HA & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8
      & H9 & H10 & HK).
    exists Σc. split; [| exact I].
    eapply ASTA_conseq; [exact HA|]. intros ms1 <-.
    split; [exact T0|].
    exists ra, sp, gp, tp, t0, t1, t2, s0, s1, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4,
      t5, t6, F, fc, m, lo.
    split; [reflexivity|]. do 10 (split; [assumption|]). exact HK.
  - intros Σc ms1 (T0 & _) _. exact T0.
  - intros Σc ms1 HP _.
    destruct HP as (_ & ra & sp & gp & tp & t0 & t1 & t2 & s0 & s1 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5
      & s6 & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & lo & -> & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9
      & H10 & HK).
    eapply (JM_bind step nexit silent MR RT).
    { exact (rtzallocJ step nexit silent MR RT AF MR_mat RAZ MALLC Σc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
               s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st n n lo
               ltac:(destruct (Z.eqb_spec n 0); lia) ltac:(lia) H2 H3 H4 H5 H6 H7 H8 H9 H10). }
    intros q st2 Σ2 ms2 (p & m2 & -> & RS & AFT & PRES & WR & ACC & LV & FR & SP & VS & CR & P0 & P16 & PT & SO).
    apply (JM_pick step nexit silent MR RT B n (fun wj => SM.mret (k (RMSA.bA p, p) wj)) st2 _ Σ2 ms2 bs).
    apply (JM_cpsP step nexit silent MR RT (St := PRG.PState) vmgrow_stable MR_P MR_mat _ _ _ Σ2 ms2 (POSTF p)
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
End JZCALLVT.
