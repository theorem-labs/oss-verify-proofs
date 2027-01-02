(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                         (layer 2): the B twin of my                   (pkg-w5ad-a6-r2), by                  alone
   (W5AD -> W5BD, W5A -> W5B, asegs -> bsegs, RtImageA -> RtImageB): the text names no image constant (TP_A is B's
   D_defs value). *)
(** * W5BD.AI.Zg_zcallD — the window malloc split out of the inflate top at zlib's DEFAULT allocator words (            ,
                ;           s2a, RtInflJd).  NEW.  g-residue's W5AR/AI/Zg_zcallA (r5/r6, staging/e3) at the default words:
    with zalloc = zcalloc, updatewindow's `jalr` runs zcalloc's four instructions, which tail-call malloc, so the split
    point is MALLOC's entry itself (e_malloc, ra = ZA_UPDW_RA), with exactly       's malloc_coreJch premises (the
    chain [unwind_ch]: SITE_TRACES l.101-102 walk inflate's and uncompress2's frame records).
    [zcall_atD PMc n Q c]: the config [c] is AT malloc's entry, at SOME runtime ghost [Σ], with malloc_coreJch's
    premises at size [n], AND for every vmgrow_stable / mat_stable PMc' and every answer [p] the rest of the run from
    malloc's post at [p] is a cps statement to [Q PMc' p]. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Mem
  Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_unwind_chain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation bsegs := RtImageB.rtb_psegs.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section ZCallD.
Variable RT : rt_sig.

(** RT_iface.malloc_post at a fixed answer [p] (g-residue's malloc_post_at, word for word) *)
Definition malloc_post_atD (Σ : rts RT) (PMc : Model -> Prop) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32)
    (n lo : Z) (m : mem) (p : Z) : config -> Prop :=
  fun c => exists (Σ' : rts RT),
    ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 p) fc m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m' /\ rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) m m'
         /\ wr_at bsegs m' p n /\ acc bsegs m' p n) c
    /\ rt_live RT Σ' = (p, n) :: rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
    /\ rt_credit RT Σ' = rt_credit RT Σ - mcost n /\ 0 < p /\ p mod 16 = 0 /\ p + n < USTACK_TOP.

Definition zcall_atD (PMc : Model -> Prop) (n : Z) (Q : (Model -> Prop) -> Z -> config -> Prop) (c : config) : Prop :=
  exists (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                t3 t4 t5 t6 F fc e_malloc m)) c
    /\ 1 <= n <= 2 ^ 30 /\ a0 = Z_to_bv 64 n /\ tp = Z_to_bv 64 TP_A
    /\ Z.of_nat (length (rt_live RT Σ)) < LIVE_MAX /\ mcost n <= rt_credit RT Σ
    /\ ART RT Σ m /\ mem_inv bsegs m /\ call_ok RT Σ m sp lo /\ unwind_ch m ra s0 sp
    /\ (forall (PMc' : Model -> Prop) (p : Z), vmgrow_stable PMc' -> mat_stable PMc' ->
          cps bsegs (malloc_post_atD Σ PMc' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc n lo m p) (Q PMc' p)).

(** the continuation is monotone in its target *)
Lemma zcall_atD_mono : forall PMc n (Q Q' : (Model -> Prop) -> Z -> config -> Prop) c,
  (forall PMc' p c', Q PMc' p c' -> Q' PMc' p c') -> zcall_atD PMc n Q c -> zcall_atD PMc n Q' c.
Proof.
  intros PMc n Q Q' c HQ (Σ & ra & sp & gp & tp & t0 & t1 & t2 & s0 & s1 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5
    & s6 & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & lo & HA & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & HK).
  exists Σ, ra, sp, gp, tp, t0, t1, t2, s0, s1, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4,
    t5, t6, F, fc, m, lo.
  do 10 (split; [assumption|]).
  intros PMc' p FD MS. eapply cps_conseq; [exact (HK PMc' p FD MS)| intros c0 H; exact H| intros c0 H; exact (HQ PMc' p c0 H)].
Qed.

(** the continuation composes with a later cps segment *)
Lemma zcall_atD_seq : forall PMc n (Q Q' : (Model -> Prop) -> Z -> config -> Prop) c,
  (forall PMc' p, vmgrow_stable PMc' -> mat_stable PMc' -> cps bsegs (Q PMc' p) (Q' PMc' p)) ->
  zcall_atD PMc n Q c -> zcall_atD PMc n Q' c.
Proof.
  intros PMc n Q Q' c HQ (Σ & ra & sp & gp & tp & t0 & t1 & t2 & s0 & s1 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5
    & s6 & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & lo & HA & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & HK).
  exists Σ, ra, sp, gp, tp, t0, t1, t2, s0, s1, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4,
    t5, t6, F, fc, m, lo.
  do 10 (split; [assumption|]).
  intros PMc' p FD MS. exact (cps_seq bsegs _ _ _ (HK PMc' p FD MS) (HQ PMc' p FD MS)).
Qed.

(** the request size may be restated by an equation *)
Lemma zcall_atD_eqn : forall PMc n n' (Q : (Model -> Prop) -> Z -> config -> Prop) c,
  n = n' -> zcall_atD PMc n Q c -> zcall_atD PMc n' Q c.
Proof. intros PMc n n' Q c E H. subst n'. exact H. Qed.
End ZCallD.
