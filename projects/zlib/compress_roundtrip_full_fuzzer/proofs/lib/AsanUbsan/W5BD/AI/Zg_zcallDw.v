(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                    (rows-gap-r3c): the B twin of my                             by name normalisation alone (W5AD -> W5BD, W5A -> W5B, asegs -> bsegs, RtImageA -> RtImageB), as              made B Zg_zcallD: the text names no image constant.                         *)
(** * W5BD.AI.Zg_zcallDw — the window malloc split, WIDE chain (       ,           ;           s4 (a), the ASan 1.4
      wild path).  NEW, beside W5AD/AI/Zg_zcallD, which is unchanged (its finite users do not move).
    [zcall_atD_w PMc n Q c]: Zg_zcallD.zcall_atD word for word, but for its chain conjunct, which is
    RT_iface.unwind_chw at the unwinder's stack top (stack_top_of (rt_sp0 RT Σ)) in place of unwind_ch: the form of
    RT_iface.malloc_contract_w's premise, so a wide malloc_coreJch (              's, TL (b)) closes it.
    [zcall_atD_w_of_fin]: the finite form gives the wide one (RT_iface.unwind_ch_w).  The other direction does not hold.
    The three lemmas of Zg_zcallD (mono, seq, eqn) for the wide form, with the same proofs. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Mem
  Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_unwind_chain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BD.AI.Zg_zcallD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation bsegs := RtImageB.rtb_psegs.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section ZCallDw.
Variable RT : rt_sig.

Definition zcall_atD_w (PMc : Model -> Prop) (n : Z) (Q : (Model -> Prop) -> Z -> config -> Prop) (c : config) : Prop :=
  exists (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                t3 t4 t5 t6 F fc e_malloc m)) c
    /\ 1 <= n <= 2 ^ 30 /\ a0 = Z_to_bv 64 n /\ tp = Z_to_bv 64 TP_A
    /\ Z.of_nat (length (rt_live RT Σ)) < LIVE_MAX /\ mcost n <= rt_credit RT Σ
    /\ ART RT Σ m /\ mem_inv bsegs m /\ call_ok RT Σ m sp lo /\ unwind_chw m (stack_top_of (rt_sp0 RT Σ)) ra s0 sp
    /\ (forall (PMc' : Model -> Prop) (p : Z), vmgrow_stable PMc' -> mat_stable PMc' ->
          cps bsegs (malloc_post_atD RT Σ PMc' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc n lo m p) (Q PMc' p)).

(** the finite form gives the wide one *)
Lemma zcall_atD_w_of_fin : forall PMc n (Q : (Model -> Prop) -> Z -> config -> Prop) c,
  zcall_atD RT PMc n Q c -> zcall_atD_w PMc n Q c.
Proof.
  intros PMc n Q c (Σ & ra & sp & gp & tp & t0 & t1 & t2 & s0 & s1 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5
    & s6 & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & lo & HA & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & HK).
  exists Σ, ra, sp, gp, tp, t0, t1, t2, s0, s1, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4,
    t5, t6, F, fc, m, lo.
  do 9 (split; [assumption|]).
  split; [exact (unwind_ch_w m _ ra s0 sp H9)| exact HK].
Qed.

(** the continuation is monotone in its target *)
Lemma zcall_atD_w_mono : forall PMc n (Q Q' : (Model -> Prop) -> Z -> config -> Prop) c,
  (forall PMc' p c', Q PMc' p c' -> Q' PMc' p c') -> zcall_atD_w PMc n Q c -> zcall_atD_w PMc n Q' c.
Proof.
  intros PMc n Q Q' c HQ (Σ & ra & sp & gp & tp & t0 & t1 & t2 & s0 & s1 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5
    & s6 & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & lo & HA & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & HK).
  exists Σ, ra, sp, gp, tp, t0, t1, t2, s0, s1, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4,
    t5, t6, F, fc, m, lo.
  do 10 (split; [assumption|]).
  intros PMc' p FD MS. eapply cps_conseq; [exact (HK PMc' p FD MS)| intros c0 H; exact H| intros c0 H; exact (HQ PMc' p c0 H)].
Qed.

(** the continuation composes with a later cps segment *)
Lemma zcall_atD_w_seq : forall PMc n (Q Q' : (Model -> Prop) -> Z -> config -> Prop) c,
  (forall PMc' p, vmgrow_stable PMc' -> mat_stable PMc' -> cps bsegs (Q PMc' p) (Q' PMc' p)) ->
  zcall_atD_w PMc n Q c -> zcall_atD_w PMc n Q' c.
Proof.
  intros PMc n Q Q' c HQ (Σ & ra & sp & gp & tp & t0 & t1 & t2 & s0 & s1 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5
    & s6 & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & lo & HA & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & HK).
  exists Σ, ra, sp, gp, tp, t0, t1, t2, s0, s1, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4,
    t5, t6, F, fc, m, lo.
  do 10 (split; [assumption|]).
  intros PMc' p FD MS. exact (cps_seq bsegs _ _ _ (HK PMc' p FD MS) (HQ PMc' p FD MS)).
Qed.

(** the request size may be restated by an equation *)
Lemma zcall_atD_w_eqn : forall PMc n n' (Q : (Model -> Prop) -> Z -> config -> Prop) c,
  n = n' -> zcall_atD_w PMc n Q c -> zcall_atD_w PMc n' Q c.
Proof. intros PMc n n' Q c E H. subst n'. exact H. Qed.
End ZCallDw.
