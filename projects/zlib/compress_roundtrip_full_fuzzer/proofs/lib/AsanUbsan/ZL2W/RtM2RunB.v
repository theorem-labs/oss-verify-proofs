(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2W/RtM2RunB.v from ZL2W/RtM2RunA.v, stage md5                                  *)
(** * ZL2W.RtM2RunB — (g-residue,           ;       's ASan composition): stream_done's contract on the round-trip
      ASan image (RtM2MemDefsB.rta_stream_done_spec, DRAFT r1) at the concrete core RtM2CoreB.rcore_cA, from its ASan
      walk (UB_stream_done).  RtM2Run.rt_stream_done_c's proof, re-cut: the walk's six field loads are checked
      against the run's shadow, which the pre carries ([sha_run m R 40]); law_sha_env gives the shadow constants and
      law_sha_place puts the run's shadow below lo.  stream_done makes no call, so no shadow is carried. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs Core.ZL2W.RtM2Run AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2KitB
  AsanUbsan.ZL2W.RtM2MemDefsB AsanUbsan.ZL2W.RtM2CoreB AsanUbsan.ZL2W.RtM2KitB2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.UB_stream_done.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** a z_stream prefix's reads: avail_in, total_in, total_out (RtM2Run.zpub_reads on this image) *)
Lemma zpub_readsA : forall m S nin ain tin nout aout tout p1 p2,
  rw_cells psegs m S (zpub nin ain tin nout aout tout p1 p2) ->
  ro_cells psegs m (S + 8) [C4 (wz ain)] /\ ro_cells psegs m (S + 16) [C8 (wz tin)]
  /\ ro_cells psegs m (S + 40) [C8 (wz tout)].
Proof.
  intros m S nin ain tin nout aout tout p1 p2 [H _]. unfold zpub in H.
  change [C8 (wz nin); C4 (wz ain); CB 4 p1; C8 (wz tin); C8 (wz nout); C4 (wz aout); CB 4 p2; C8 (wz tout)]
    with ([C8 (wz nin)] ++ [C4 (wz ain)] ++ [CB 4 p1] ++ [C8 (wz tin)] ++ [C8 (wz nout); C4 (wz aout); CB 4 p2]
          ++ [C8 (wz tout)]) in H.
  apply roc_app in H. destruct H as [_ H]. apply roc_app in H. destruct H as [HA H].
  apply roc_app in H. destruct H as [_ H]. apply roc_app in H. destruct H as [HT H].
  apply roc_app in H. destruct H as [_ HO].
  cbn [cells_size csize] in *.
  split; [eapply roc_eq; [exact HA| lia]|]. split; [eapply roc_eq; [exact HT| lia]| eapply roc_eq; [exact HO| lia]].
Qed.

Lemma end_readA : forall m A (a b c : word) d, rw_cells psegs m A [C8 a; C8 b; C8 c; C4 d] ->
  ro_cells psegs m (A + 24) [C4 d].
Proof.
  intros m A a b c d [H _]. change [C8 a; C8 b; C8 c; C4 d] with ([C8 a; C8 b; C8 c] ++ [C4 d]) in H.
  apply roc_app in H. destruct H as [_ H]. eapply roc_eq; [exact H| cbn [cells_size csize]; lia].
Qed.

Section RunA.
Context {St ptr Cl : Type}.
Variable e : rt_eff (@M St) ptr.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable hstk : rt_hcallee -> Z.
Variable dsr : zDS z -> mem -> Z -> Prop.
Variable isr : zIS z -> mem -> Z -> Prop.
Variable dsown : zDS z -> list (ptr * Z).
Variable isown : zIS z -> list (ptr * Z).
Hypothesis LAWS : env_laws psegs addr env frame client.
Hypothesis MON : rt_eff_spec_monad e.
Hypothesis DSR_K : forall ds m m' S, dsr ds m S -> keeps psegs ((S + 48, S + 112) :: fp_of addr (dsown ds)) m m' ->
  dsr ds m' S.
Hypothesis ISR_K : forall is m m' S, isr is m S -> keeps psegs ((S + 48, S + 112) :: fp_of addr (isown is)) m m' ->
  isr is m' S.
Hypothesis LSE : law_sha_env env.
Hypothesis LSP : law_sha_place env client.
Hypothesis HSD : 16 <= hstk HStreamDone.
(** r3: the client laws (the run may lie in a fake frame below lo) *)
Hypothesis CLAWS : client_laws env frame client.

Local Notation rcore := (rcore_cA z addr dsr isr).
Local Notation rown := (rown_c z dsown isown).

Theorem rta_stream_done_c : rta_stream_done_spec e z addr env frame client hstk rcore rown.
Proof.
  intros Ob r R PL total ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m c s lo E (A0 & A1 & RC & SPR & TR & RR & (RM8 & ZR) & CLR) AL ALN FRM.
  unfold RT_RUN in RR, CLR. pose proof (bv_unsigned_in_range 64 sp) as SPRG.
  unfold bv_modulus in SPRG. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPRG.
  pose proof LAWS as LW. destruct LW as (L_mi & L_stk & L_ssep & _ & L_own & _).
  pose proof CLAWS as CLW. destruct CLW as (_ & _ & LCS).
  pose proof (LCS _ _ _ _ _ _ _ R 320 E CLR) as RLO.
  destruct (LSE _ _ _ _ _ _ _ E) as ((SHC & _) & DYN).  (* r5: LA1 has no free-stack conjunct *)
  pose proof (sha_place_al env client _ _ _ _ _ _ _ R 320 LSP E CLR RM8 ltac:(lia)) as SRL.
  replace ((320 + 7) / 8) with 40 in SRL by reflexivity.
  pose proof RC as (RCL & DS & IS).
  pose proof RCL as (C0 & (n1 & o1 & q1 & p1 & p1' & C1) & (n2 & o2 & q2 & p2 & p2' & C2 & _) & C3 & G5 & G6 & _).
  destruct (zpub_readsA _ _ _ _ _ _ _ _ _ _ C1) as (_ & DTI & DTO).
  destruct (zpub_readsA _ _ _ _ _ _ _ _ _ _ C2) as (IAV & ITI & ITO).
  pose proof (end_readA _ _ _ _ _ _ C3) as IEND.
  unfold mstream_done.
  destruct (m_end z r) eqn:EE; cbn [negb]; [| apply (implM_eabort e MON)].
  destruct ((zc_dtin z (m_ds z r) =? total) && (zc_itout z (m_is z r) =? total)
            && (zc_itin z (m_is z r) =? zc_dtout z (m_ds z r))) eqn:EC; cbn [negb]; [| apply (implM_eabort e MON)].
  apply andb_true_iff in EC. destruct EC as [EC EC3]. apply andb_true_iff in EC. destruct EC as [EC1 EC2].
  apply Z.eqb_eq in EC1, EC2, EC3.
  destruct (is_nil (m_iin z r)) eqn:EN; cbn [negb]; [| apply (implM_eabort e MON)].
  assert (LI : rlen (m_iin z r) = 0) by (destruct (m_iin z r); [reflexivity| discriminate]).
  apply (implM_eret e MON).
  pose proof (L_stk _ _ _ _ _ _ _ E) as STK.
  eapply evt_mono.
  { apply (UB_stream_done.rtb_stream_done_proof ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
             s9 s10 s11 t3 t4 t5 t6 F fc m lo R total 1 total (zc_dtout z (m_ds z r) mod 2 ^ 64)
             (zc_dtout z (m_ds z r) mod 2 ^ 64) total 0).
    all: first [exact STK| exact DYN| exact SHC| exact ZR| exact RM8| lia| exact A0| exact A1
               | exact (L_mi _ _ _ _ _ _ _ E)| idtac].
    - rewrite <- EC1. eapply roc_eq; [exact DTI| lia].
    - rewrite wz_mod. eapply roc_eq; [exact DTO| lia].
    - replace (wz 0) with (wz (rlen (m_iin z r))) by (rewrite LI; reflexivity). eapply roc_eq; [exact IAV| lia].
    - rewrite wz_mod, <- EC3. eapply roc_eq; [exact ITI| lia].
    - rewrite <- EC2. eapply roc_eq; [exact ITO| lia].
    - try rewrite EE in IEND. eapply roc_eq; [exact IEND| lia]. }
  intros ms' (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MU & WM & MI & _).
  assert (SUB : sub_fp [(bv_unsigned sp - 16, bv_unsigned sp)] ((lo, bv_unsigned sp) :: fp_of addr (Ob ++ rown r))).
  { intros x Hx. cbn [outside] in *. destruct Hx as [Hx _]. split; [lia| exact I]. }
  destruct (L_own c s m m' (Ob ++ rown r) sp tp lo E ltac:(eapply munch_weaken; [exact SUB| exact MU]) WM MI) as [E' FR'].
  exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F, fc, m'.
  pose proof (L_ssep _ _ _ _ _ _ _ E) as SSEP0. rewrite fp_of_app in SSEP0. apply Forall_app in SSEP0.
  destruct SSEP0 as [SSEPO _].
  split; [reflexivity|]. split; [exact FRM|]. split; [exact E'|]. split; [exact FR'|].
  split.
  { (* r7 ((R) mirrored): stream_done writes only its frame, so the harness's other blocks are kept *)
    eapply keeps_of_munch; [exact MU| exact WM|]. unfold apart_iv. constructor; [| constructor].
    eapply Forall_impl; [| exact SSEPO]. intros [l h]; cbn [fst snd]; lia. }
  eapply (rcore_cA_xport z addr dsr isr dsown isown DSR_K ISR_K); [exact RC| exact MU| exact WM| exact MI|].
  pose proof (L_ssep _ _ _ _ _ _ _ E) as SSEP. rewrite fp_of_app in SSEP. apply Forall_app in SSEP. destruct SSEP as [_ SSEP].
  unfold apart_iv. constructor; [| constructor].
  constructor; [cbn [fst snd]; unfold RT_ES; lia|].
  eapply Forall_impl; [| exact SSEP]. intros [l h]; cbn [fst snd]; lia.
Qed.

End RunA.
