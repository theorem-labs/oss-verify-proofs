(* SPDX-License-Identifier: MIT *)
(** * W5AR.AI.Zg_zcallAT — the window malloc split at the harness allocator with the start state and the post-malloc
      state named.  NEW, beside Zg_zcallA, which is unchanged.
    [malloc_post_ats Σ Σ' ..]: Zg_zcallA.malloc_post_at's body at a GIVEN end state Σ'; malloc_post_at is its
    existential ([malloc_post_at_ex]).
    [zcall_atT Σ0 PMc n Q c]: Zg_zcallA.zcall_at with (i) the ARTM transfer from Σ0 to the allocator-entry state Σ
    and (ii) a continuation for EVERY post-malloc state Σ2, [cps (malloc_post_ats Σ Σ2 ..) (Q Σ2 PMc' p)], so that Q
    can state the ARTM transfer from Σ2 (an ARTM transfer from the start state is false when malloc makes a map).
    [zcall_atT_forget]: it gives zcall_at at [fun PMc p c => exists Σ2, Q Σ2 PMc p c].
    [zcall_atT_pre]: the start state moves back along an ARTM transfer.  mono / seq / eqn as in Zg_zcallA. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Tac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_unwind_chain.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Zg_zcallA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtImageA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.U_rt_zalloc OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.UA_rt_alloc.
Local Notation asegs := RtImageA.rta_psegs.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section ZCallT.
Variable RT : rt_sig.

Definition malloc_post_ats (Σ Σ' : rts RT) (PMc : Model -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (n lo : Z) (m : mem) (p : Z) : config -> Prop :=
  fun c =>
    ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 p) fc m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m' /\ rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) m m'
         /\ wr_at asegs m' p n /\ acc asegs m' p n) c
    /\ rt_live RT Σ' = (p, n) :: rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
    /\ rt_credit RT Σ' = rt_credit RT Σ - mcost n /\ 0 < p /\ p mod 16 = 0 /\ p + n < USTACK_TOP.

(** malloc_post_at is the existential of malloc_post_ats over the end state *)
Lemma malloc_post_at_ex : forall (Σ : rts RT) PMc (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) fc n lo m p c,
  malloc_post_at RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc n lo m p c
  <-> exists Σ', malloc_post_ats Σ Σ' PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc n lo m p c.
Proof. intros. split; intros H; exact H. Qed.

Definition zcall_atT (Σ0 : rts RT) (PMc : Model -> Prop) (n : Z)
    (Q : rts RT -> (Model -> Prop) -> Z -> config -> Prop) (c : config) : Prop :=
  exists (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    (forall mo, ARTM RT Σ0 mo -> ARTM RT Σ mo)
    /\ ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                t3 t4 t5 t6 F fc RtImageA.rta_zalloc_entry m)) c
    /\ 1 <= n <= 0x8000000 /\ U_rt_zalloc.rt_zalloc_n a1 a2 = n /\ tp = Z_to_bv 64 0x5fa550
    /\ Z.of_nat (length (rt_live RT Σ)) < LIVE_MAX /\ mcost n <= rt_credit RT Σ
    /\ ART RT Σ m /\ mem_inv asegs m /\ call_ok RT Σ m sp lo /\ lo + RT_STACK + 16 <= bv_unsigned sp
    /\ (exists ras, In (UA_rt_alloc.rta_zalloc_ret1 :: ras) SITE_TRACES /\ ras <> []
                    /\ uw_chain USTACK_TOP m (bv_unsigned sp) (bv_unsigned s0) ras)
    /\ (forall (PMc' : Model -> Prop) (p : Z) (Σ2 : rts RT), vmgrow_stable PMc' -> mat_stable PMc' ->
          cps asegs (malloc_post_ats Σ Σ2 PMc' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc n lo m p) (Q Σ2 PMc' p)).

(** forgetting the two states gives the split *)
Lemma zcall_atT_forget : forall Σ0 PMc n (Q : rts RT -> (Model -> Prop) -> Z -> config -> Prop) c,
  zcall_atT Σ0 PMc n Q c -> zcall_at RT PMc n (fun PMc' p c' => exists Σ2, Q Σ2 PMc' p c') c.
Proof.
  intros Σ0 PMc n Q c (Σ & ra & sp & gp & tp & t0 & t1 & t2 & s0 & s1 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4
    & s5 & s6 & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & lo & _ & HA & H1 & H2 & H3 & H4 & H5 & H6 & H7
    & H8 & H9 & H10 & HK).
  exists Σ, ra, sp, gp, tp, t0, t1, t2, s0, s1, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4,
    t5, t6, F, fc, m, lo.
  do 11 (split; [assumption|]).
  intros PMc' p FD MS. unfold malloc_post_at.
  apply (cps_ex asegs (fun Σ2 c0 => malloc_post_ats Σ Σ2 PMc' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                       fc n lo m p c0)).
  intros Σ2. eapply cps_conseq; [exact (HK PMc' p Σ2 FD MS)| intros c0 H; exact H| intros c0 H; exists Σ2; exact H].
Qed.

(** the start state moves back along an ARTM transfer *)
Lemma zcall_atT_pre : forall Σ0 Σ0' PMc n (Q : rts RT -> (Model -> Prop) -> Z -> config -> Prop) c,
  (forall mo, ARTM RT Σ0' mo -> ARTM RT Σ0 mo) -> zcall_atT Σ0 PMc n Q c -> zcall_atT Σ0' PMc n Q c.
Proof.
  intros Σ0 Σ0' PMc n Q c TR (Σ & ra & sp & gp & tp & t0 & t1 & t2 & s0 & s1 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3
    & s4 & s5 & s6 & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & lo & T0 & HR).
  exists Σ, ra, sp, gp, tp, t0, t1, t2, s0, s1, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4,
    t5, t6, F, fc, m, lo.
  split; [intros mo H; exact (T0 mo (TR mo H))| exact HR].
Qed.

(** the continuation is monotone in its target *)
Lemma zcall_atT_mono : forall Σ0 PMc n (Q Q' : rts RT -> (Model -> Prop) -> Z -> config -> Prop) c,
  (forall Σ2 PMc' p c', Q Σ2 PMc' p c' -> Q' Σ2 PMc' p c') -> zcall_atT Σ0 PMc n Q c -> zcall_atT Σ0 PMc n Q' c.
Proof.
  intros Σ0 PMc n Q Q' c HQ (Σ & ra & sp & gp & tp & t0 & t1 & t2 & s0 & s1 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3
    & s4 & s5 & s6 & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & lo & T0 & HA & H1 & H2 & H3 & H4 & H5 & H6
    & H7 & H8 & H9 & H10 & HK).
  exists Σ, ra, sp, gp, tp, t0, t1, t2, s0, s1, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4,
    t5, t6, F, fc, m, lo.
  do 12 (split; [assumption|]).
  intros PMc' p Σ2 FD MS.
  eapply cps_conseq; [exact (HK PMc' p Σ2 FD MS)| intros c0 H; exact H| intros c0 H; exact (HQ Σ2 PMc' p c0 H)].
Qed.

(** the continuation composes with a later cps segment *)
Lemma zcall_atT_seq : forall Σ0 PMc n (Q Q' : rts RT -> (Model -> Prop) -> Z -> config -> Prop) c,
  (forall Σ2 PMc' p, vmgrow_stable PMc' -> mat_stable PMc' -> cps asegs (Q Σ2 PMc' p) (Q' Σ2 PMc' p)) ->
  zcall_atT Σ0 PMc n Q c -> zcall_atT Σ0 PMc n Q' c.
Proof.
  intros Σ0 PMc n Q Q' c HQ (Σ & ra & sp & gp & tp & t0 & t1 & t2 & s0 & s1 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3
    & s4 & s5 & s6 & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & lo & T0 & HA & H1 & H2 & H3 & H4 & H5 & H6
    & H7 & H8 & H9 & H10 & HK).
  exists Σ, ra, sp, gp, tp, t0, t1, t2, s0, s1, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4,
    t5, t6, F, fc, m, lo.
  do 12 (split; [assumption|]).
  intros PMc' p Σ2 FD MS. exact (cps_seq asegs _ _ _ (HK PMc' p Σ2 FD MS) (HQ Σ2 PMc' p FD MS)).
Qed.

(** the request size may be restated by an equation *)
Lemma zcall_atT_eqn : forall Σ0 PMc n n' (Q : rts RT -> (Model -> Prop) -> Z -> config -> Prop) c,
  n = n' -> zcall_atT Σ0 PMc n Q c -> zcall_atT Σ0 PMc n' Q c.
Proof. intros Σ0 PMc n n' Q c E H. subst n'. exact H. Qed.
End ZCallT.
