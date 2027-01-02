(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2W/RtM2RunJB.v from ZL2W/RtM2RunJ.v, stage md5                                  *)
(** * ZL2W.RtM2RunJB — stream_done's contract at J (              ,           ; my half of g-residue's JM
      re-instantiation,           s2, split       ).  NEW.  r1: over g-residue's statement layer w5ab/j4
      (RtM2MemDefsJB 712f153e, RtEnvLawsJB dfeae9c3, GzCallJB r2 24f26cc5) and its J kit RtM2KitB2J.

    RtM2RunB.rta_stream_done_c's proof, at JM (W5D/ImplJA) in place of implM:
    - the pre's ghost link [gl Σ ..] starts the walk's invariant (GzCallJB.envGJ_of_gl);
    - the one env step (the frame write, law_own_write) is taken at the invariant too (RtEnvLawsJB.lawJ_own_write);
    - the post's link is that invariant's witness, re-chosen along GHeq (GzCallJB.JM_post_ghost).
    stream_done makes no call, so the ghost never moves. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
(* RT_iface is Required, not Imported (RtM2KitB2J: its entry constants would shadow RtMProg's effects) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs Core.ZL2W.RtM2Run AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2KitB
  AsanUbsan.ZL2W.RtM2MemDefsB AsanUbsan.ZL2W.RtM2CoreB AsanUbsan.ZL2W.RtM2KitB2 AsanUbsan.ZL2W.RtM2RunB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.GzCallJB
  AsanUbsan.ZL2W.RtM2MemDefsJB AsanUbsan.ZL2W.RtM2KitB2J.
(** K r2 (g-residue           , sole editor of the 8 walks by               's        offer): LAWSJ takes
    env_lawsJ2 (this walk reads only the own-write law). *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtEnvLawsJB
  AsanUbsan.ZL2W.RtEnvLawsJ2B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.UB_stream_done.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section RunJ.
(** the J instance *)
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : RT_iface.rt_sig.
Context {St ptr Cl : Type}.
(** JM_evt, as the J kit takes it (RtM2KitB2J's JMEVT) *)
Hypothesis JMEVT : JM_evt_stmt step nexit silent MR RT (St := St).
(** RtM2RunB's own parameters and hypotheses, word for word *)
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
Hypothesis CLAWS : client_laws env frame client.
(** the ghost link (GzCallJB r2) and the J companions of the env laws (RtEnvLawsJB) *)
Variable gl : RT_iface.rts RT -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable ffr : Cl -> St -> Z -> Prop.
Hypothesis LAWSJ : RtEnvLawsJ2B.env_lawsJ2 RT addr env client ffr gl.

Local Notation rcore := (rcore_cA z addr dsr isr).
Local Notation rown := (rown_c z dsown isown).

(** the e-monad steps at JM, from the J kit *)
Local Notation JM_eret_l := (JM_eret step nexit silent MR RT e MON JMEVT).
Local Notation JM_eabort_l := (JM_eabort step nexit silent MR RT e MON).

Theorem rta_stream_done_cJ :
  rta_stream_done_specJ step nexit silent MR RT e z addr env frame client hstk rcore rown gl.
Proof using step nexit silent MR RT St ptr Cl JMEVT e z addr env frame client hstk dsr isr dsown isown LAWS MON DSR_K ISR_K LSE LSP HSD CLAWS gl ffr LAWSJ.
  intros Ob r R PL total ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m c s lo Σ E HG (A0 & A1 & RC & SPR & TR & RR & (RM8 & ZR) & CLR) AL ALN FRM.
  apply (JM_post_ghost step nexit silent MR RT).
  unfold RT_RUN in RR, CLR. pose proof (bv_unsigned_in_range 64 sp) as SPRG.
  unfold bv_modulus in SPRG. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPRG.
  pose proof LAWS as LW. destruct LW as (L_mi & L_stk & L_ssep & _ & L_own & _).
  pose proof LAWSJ as LWJ. destruct LWJ as (_ & _ & LJ_own & _).
  pose proof CLAWS as CLW. destruct CLW as (_ & _ & LCS).
  pose proof (LCS _ _ _ _ _ _ _ R 320 E CLR) as RLO.
  destruct (LSE _ _ _ _ _ _ _ E) as ((SHC & _) & DYN).
  pose proof (sha_place_al env client _ _ _ _ _ _ _ R 320 LSP E CLR RM8 ltac:(lia)) as SRL.
  replace ((320 + 7) / 8) with 40 in SRL by reflexivity.
  pose proof RC as (RCL & DS & IS).
  pose proof RCL as (C0 & (n1 & o1 & q1 & p1 & p1' & C1) & (n2 & o2 & q2 & p2 & p2' & C2 & _) & C3 & G5 & G6 & _).
  destruct (zpub_readsA _ _ _ _ _ _ _ _ _ _ C1) as (_ & DTI & DTO).
  destruct (zpub_readsA _ _ _ _ _ _ _ _ _ _ C2) as (IAV & ITI & ITO).
  pose proof (end_readA _ _ _ _ _ _ C3) as IEND.
  unfold mstream_done.
  destruct (m_end z r) eqn:EE; cbn [negb]; [| apply JM_eabort_l].
  destruct ((zc_dtin z (m_ds z r) =? total) && (zc_itout z (m_is z r) =? total)
            && (zc_itin z (m_is z r) =? zc_dtout z (m_ds z r))) eqn:EC; cbn [negb]; [| apply JM_eabort_l].
  apply andb_true_iff in EC. destruct EC as [EC EC3]. apply andb_true_iff in EC. destruct EC as [EC1 EC2].
  apply Z.eqb_eq in EC1, EC2, EC3.
  destruct (is_nil (m_iin z r)) eqn:EN; cbn [negb]; [| apply JM_eabort_l].
  assert (LI : rlen (m_iin z r) = 0) by (destruct (m_iin z r); [reflexivity| discriminate]).
  apply JM_eret_l.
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
  assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (Ob ++ rown r)) m m')
    by (eapply munch_weaken; [exact SUB| exact MU]).
  destruct (L_own c s m m' (Ob ++ rown r) sp tp lo E MU' WM MI) as [E' FR'].
  (* J: the frame write at the walk's invariant, then its witness is the post's ghost *)
  destruct (LJ_own Σ c s m m' (Ob ++ rown r) sp tp lo (envGJ_of_gl RT gl Σ c s m (Ob ++ rown r) sp tp lo HG) MU' WM MI)
    as (Σ'' & HG'' & EQ).
  exists Σ''. split; [exact EQ|]. split; [| exact HG''].
  exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F, fc, m'.
  pose proof (L_ssep _ _ _ _ _ _ _ E) as SSEP0. rewrite fp_of_app in SSEP0. apply Forall_app in SSEP0.
  destruct SSEP0 as [SSEPO _].
  split; [reflexivity|]. split; [exact FRM|]. split; [exact E'|]. split; [exact FR'|].
  split.
  { eapply keeps_of_munch; [exact MU| exact WM|]. unfold apart_iv. constructor; [| constructor].
    eapply Forall_impl; [| exact SSEPO]. intros [l h]; cbn [fst snd]; lia. }
  eapply (rcore_cA_xport z addr dsr isr dsown isown DSR_K ISR_K); [exact RC| exact MU| exact WM| exact MI|].
  pose proof (L_ssep _ _ _ _ _ _ _ E) as SSEP. rewrite fp_of_app in SSEP. apply Forall_app in SSEP. destruct SSEP as [_ SSEP].
  unfold apart_iv. constructor; [| constructor].
  constructor; [cbn [fst snd]; unfold RT_ES; lia|].
  eapply Forall_impl; [| exact SSEP]. intros [l h]; cbn [fst snd]; lia.
Qed.

End RunJ.
