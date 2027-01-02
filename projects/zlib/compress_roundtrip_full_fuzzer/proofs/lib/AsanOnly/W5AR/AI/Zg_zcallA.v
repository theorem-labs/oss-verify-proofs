(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5AR.AI.Zg_zcallA — item (4), the window malloc split out of the inflate top (g-residue,           ;          ).
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
    NEW.  [zcall_at PMc n Q c]: the config [c] is AT the rt_zalloc call (entry rta_zalloc_entry), at SOME runtime ghost
    [Σ], with exactly rtzalloc_proof_ch's premises, AND, for every vmgrow_stable / mat_stable PMc' and every pointer [p] the
    call may answer, the rest of the run from that answer ([malloc_post_at]: malloc_post at the fixed [p]) is a cps
    statement to [Q PMc' p].  The target may name [p], so the window the post describes is the one the malloc gave.
    The split lemmas of updatewindow, of leave's call and of the inflate top end in [zcall_at]; the context each level
    needs after the call lives inside the continuation's proof, and is never restated.  At J: JM_cps over the prefix,
    the rt_zalloc call by the J contract, JM_pick, JM_cps over the continuation.
    r2: the ghost is existential.  r3: the continuation is indexed by the malloc's answer [p].  r4: the request size [n]
    is a parameter (the model's zalloc names it).  r5 (          , the e3 rebase): the continuation's class is the V
    class [vmgrow_stable] (W5A/A/RT_vmgrow), as e3 (pc-inflate 4be0ffd7) and the V-class J lift JM_cps. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Mem
  Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_unwind_chain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA Core.ZL2W.U_rt_zalloc
  AsanOnly.ZL2W.UA_rt_alloc.
Local Notation asegs := RtImageA.rta_psegs.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section ZCall.
Variable RT : rt_sig.

(** RT_iface.malloc_post at a fixed answer [p] *)
Definition malloc_post_at (Σ : rts RT) (PMc : Model -> Prop) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32)
    (n lo : Z) (m : mem) (p : Z) : config -> Prop :=
  fun c => exists (Σ' : rts RT),
    ASTA RT Σ' PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 p) fc m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m' /\ rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) m m'
         /\ wr_at asegs m' p n /\ acc asegs m' p n) c
    /\ rt_live RT Σ' = (p, n) :: rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
    /\ rt_credit RT Σ' = rt_credit RT Σ - mcost n /\ 0 < p /\ p mod 16 = 0 /\ p + n < USTACK_TOP.

Lemma malloc_post_at_of : forall Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc n lo m c,
  malloc_post RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc n lo m c ->
  exists p, malloc_post_at Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc n lo m p c.
Proof. intros until c. intros (Σ' & p & H). exists p, Σ'. exact H. Qed.

Definition zcall_at (PMc : Model -> Prop) (n : Z) (Q : (Model -> Prop) -> Z -> config -> Prop) (c : config) : Prop :=
  exists (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                t3 t4 t5 t6 F fc RtImageA.rta_zalloc_entry m)) c
    /\ 1 <= n <= 0x8000000 /\ U_rt_zalloc.rt_zalloc_n a1 a2 = n /\ tp = Z_to_bv 64 0x5fa550
    /\ Z.of_nat (length (rt_live RT Σ)) < LIVE_MAX /\ mcost n <= rt_credit RT Σ
    /\ ART RT Σ m /\ mem_inv asegs m /\ call_ok RT Σ m sp lo /\ lo + RT_STACK + 16 <= bv_unsigned sp
    /\ (exists ras, In (UA_rt_alloc.rta_zalloc_ret1 :: ras) SITE_TRACES /\ ras <> []
                    /\ uw_chain USTACK_TOP m (bv_unsigned sp) (bv_unsigned s0) ras)
    /\ (forall (PMc' : Model -> Prop) (p : Z), vmgrow_stable PMc' -> mat_stable PMc' ->
          cps asegs (malloc_post_at Σ PMc' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc n lo m p) (Q PMc' p)).

(** the continuation is monotone in its target *)
Lemma zcall_at_mono : forall PMc n (Q Q' : (Model -> Prop) -> Z -> config -> Prop) c,
  (forall PMc' p c', Q PMc' p c' -> Q' PMc' p c') -> zcall_at PMc n Q c -> zcall_at PMc n Q' c.
Proof.
  intros PMc n Q Q' c HQ (Σ & ra & sp & gp & tp & t0 & t1 & t2 & s0 & s1 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5
    & s6 & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & lo & HA & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9
    & H10 & HK).
  exists Σ, ra, sp, gp, tp, t0, t1, t2, s0, s1, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4,
    t5, t6, F, fc, m, lo.
  do 11 (split; [assumption|]).
  intros PMc' p FD MS. eapply cps_conseq; [exact (HK PMc' p FD MS)| intros c0 H; exact H| intros c0 H; exact (HQ PMc' p c0 H)].
Qed.

(** the continuation composes with a later cps segment *)
Lemma zcall_at_seq : forall PMc n (Q Q' : (Model -> Prop) -> Z -> config -> Prop) c,
  (forall PMc' p, vmgrow_stable PMc' -> mat_stable PMc' -> cps asegs (Q PMc' p) (Q' PMc' p)) ->
  zcall_at PMc n Q c -> zcall_at PMc n Q' c.
Proof.
  intros PMc n Q Q' c HQ (Σ & ra & sp & gp & tp & t0 & t1 & t2 & s0 & s1 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5
    & s6 & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & lo & HA & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9
    & H10 & HK).
  exists Σ, ra, sp, gp, tp, t0, t1, t2, s0, s1, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4,
    t5, t6, F, fc, m, lo.
  do 11 (split; [assumption|]).
  intros PMc' p FD MS. exact (cps_seq asegs _ _ _ (HK PMc' p FD MS) (HQ PMc' p FD MS)).
Qed.
(** r5: the request size may be restated by an equation (the inflate top's i_wszPA = the leave state's iwsz) *)
Lemma zcall_at_eqn : forall PMc n n' (Q : (Model -> Prop) -> Z -> config -> Prop) c,
  n = n' -> zcall_at PMc n Q c -> zcall_at PMc n' Q c.
Proof. intros PMc n n' Q c E H. subst n'. exact H. Qed.
End ZCall.
