(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* The drain loop over dl_sigP: besides dl_sig, every runtime map of the loop state stays a map of the loop's
   start state.  dl_finP is dl_fin over dl_sigP. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Mem
  ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr Asan.Lib.ImageA
  ubsan_halts.Lib.Exec Asan.Lib.RzCPS ubsan_halts.Lib.MState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.R_sizeclass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_glue_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_thread.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_depot_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_quar_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_qrec_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_qrecycle.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_qdorec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_qcbrec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freelift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_geo0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freestate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_led.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_start.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_geo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_ldefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_art4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_drain_fsb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_loop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_istmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_istmtP.

Definition dl_finP (p : dlp) : config -> Prop :=
  fun cf => exists Σ' : rtsA, ASTA RTA Σ' (dl_PMc p) (dl_R p Σ') cf /\ rt_wfP Σ' [] /\ dl_sigP p Σ'.

Lemma dl_finP_fin : forall p cf, dl_finP p cf -> dl_fin p cf.
Proof. intros p cf (Σ' & H1 & H2 & H3 & _). exists Σ'. exact (conj H1 (conj H2 H3)). Qed.

Section DLoopP.
Variable p : dlp.
#[local] Notation Σ0 := (dl_Σ0 p).
#[local] Notation usp := (dl_usp p).
#[local] Notation lo := (dl_lo p).
#[local] Notation PMc := (dl_PMc p).
#[local] Notation C := (dl_usp p - 2288).
#[local] Notation T := (l_T (lay (dl_Σ0 p))).
#[local] Notation SB := (l_SB (lay (dl_Σ0 p))).
Hypothesis MST : mat_stable (dl_PMc p).
Hypothesis HLO : l_ACEIL (lay (dl_Σ0 p)) <= dl_lo p.
Hypothesis HLO2 : dl_lo p + 0x4000 <= dl_usp p + -2208.
Hypothesis HSP : dl_usp p <= 2 ^ 47.
Hypothesis HG0 : geo_ok (dl_Σ0 p).
#[local] Notation FIN := (dl_finP p).

Hypothesis ITEMP : forall (j : list byte) (Σk : rtsA) (b : Z) (ib : nat) (ents : list (Z * Z)) (i : nat) (rest : list batch),
  (i < length ents)%nat -> rt_wfP Σk ((b, skipn i ents) :: rest) -> dl_sigP p Σk ->
  nth_error (r_st (pr Σk 24)) ib = Some CkBatch -> b = p_abeg (l_SB (lay Σk)) 24 ib ->
  cps asegs (ASTA RTA Σk PMc (dl_Q p j b ents i rest Σk))
    (fun cf => exists Σk' : rtsA, ASTA RTA Σk' PMc (dl_N p j b ents i rest Σk') cf
       /\ (rt_wfP Σk' ((b, skipn (S i) ents) :: rest) /\ dl_sigP p Σk' /\ nth_error (r_st (pr Σk' 24)) ib = Some CkBatch)).
Hypothesis BATCHP : forall (j : list byte) (Σk : rtsA) (b : Z) (ib : nat) (ents : list (Z * Z)) (rest : list batch),
  rt_wfP Σk ((b, []) :: rest) -> dl_sigP p Σk ->
  nth_error (r_st (pr Σk 24)) ib = Some CkBatch -> b = p_abeg (l_SB (lay Σk)) 24 ib ->
  cps asegs (ASTA RTA Σk PMc (dl_D p j b ents rest Σk))
    (fun cf => exists Σk' : rtsA, ASTA RTA Σk' PMc (dl_B p j rest Σk') cf /\ (rt_wfP Σk' rest /\ dl_sigP p Σk')).

Lemma dl_from_NP : forall k j Σk b ib ents i rest, length ents = (S i + k)%nat ->
  rt_wfP Σk ((b, skipn (S i) ents) :: rest) -> dl_sigP p Σk ->
  nth_error (r_st (pr Σk 24)) ib = Some CkBatch -> b = p_abeg (l_SB (lay Σk)) 24 ib ->
  cps asegs (ASTA RTA Σk PMc (dl_N p j b ents i rest Σk))
    (fun cf => exists Σk' : rtsA, ASTA RTA Σk' PMc (dl_B p j rest Σk') cf /\ (rt_wfP Σk' rest /\ dl_sigP p Σk')).
Proof using MST HLO HLO2 HSP HG0 ITEMP BATCHP.

  induction k as [|k IH]; intros j Σk b ib ents i rest Hlen HWP HS Hib Eb.
  -
    assert (Hsk : skipn (S i) ents = []) by (apply skipn_all2; lia).
    rewrite Hsk in HWP.
    eapply (cps_seq asegs); [|exact (BATCHP j Σk b ib ents rest HWP HS Hib Eb)].
    apply (dl_evt Σk PMc _ _ MST).
    intros ms (ra0 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m & -> & DM & QB).
    pose proof (dl_nums p HLO HLO2 HSP HG0) as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9).
    pose proof (geo_of_wfP _ _ HWP) as HG. pose proof (proj1 HS) as (El & _).
    pose proof ((dl_bslot p HLO HLO2 HSP HG0) Σk ib HG El Hib) as (B1 & B2 & B3 & B4). rewrite El in Eb. subst b.
    pose proof DM as (_ & MI & ST & _).

    eapply evt_mono; [apply (drec_next_deal_spec ra0 (dl_gp p) (Z_to_bv 64 tpA) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (dl_s10 p) (dl_s11 p)
                               t3 t4 t5 t6 (dl_F p) (dl_fc p) m (l_ACEIL (lay Σ0)) C SB lo (T + 208) (usp - 2128) j
                               (Z_to_bv 64 0x37df0) (dl_r0 p) (dl_r1 p) (dl_r2 p) (dl_r3 p) (dl_r4 p) (dl_r5 p) (dl_r6 p) (dl_r7 p)
                               (dl_r8 p) (dl_r9 p) _ ents rest i)|].
    1: lia. 1: exact B3. 1: exact B4. 1: exact N2. 1: lia. 1: exact ((dl_drec p) j Σk rest m DM El). 1: exact QB. 1: exact ST. 1: exact N3.
    1: lia. 1: lia. 1: exact MI.
    intros ms' (t0' & t1' & t2' & a4' & a5' & a6' & a7' & s6' & s7' & s8' & s9' & t3' & t4' & t5' & t6' & m' & -> & MU & WM & MI' & DM' & QB' & ST').
    exists t0', t1', t2', a4', a5', a6', a7', s6', s7', s8', s9', t3', t4', t5', t6', m'. split; [reflexivity|]. split; [|exact QB'].
    pose proof HWP as (_ & _ & Hlive & _ & _ & _ & _ & Hdep & _).
    exact ((dl_mem_step p HLO HLO2 HSP HG0) j Σk rest rest m m' [] DM HG (proj1 HS) Hlive Hdep (hqb_of_wfP _ _ HWP) (Forall_nil _) MU WM MI' ST' DM').
  -
    pose proof (proj1 HS) as (El & _).
    eapply (cps_seq asegs); [| eapply (cps_seq asegs); [exact (ITEMP j Σk b ib ents (S i) rest ltac:(lia) HWP HS Hib Eb)|]].
    + apply (dl_evt Σk PMc _ _ MST).
      intros ms (ra0 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m & -> & DM & QB).
      pose proof (dl_nums p HLO HLO2 HSP HG0) as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9).
      pose proof (geo_of_wfP _ _ HWP) as HG.
      pose proof ((dl_bslot p HLO HLO2 HSP HG0) Σk ib HG El Hib) as (B1 & B2 & B3 & B4). rewrite El in Eb. subst b.
      pose proof DM as (_ & MI & ST & _).
      eapply evt_mono; [apply (drec_next_qcb_spec ra0 (dl_gp p) (Z_to_bv 64 tpA) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (dl_s10 p) (dl_s11 p)
                                 t3 t4 t5 t6 (dl_F p) (dl_fc p) m C SB lo (T + 208) (usp - 2128) j
                                 (Z_to_bv 64 0x37df0) (dl_r0 p) (dl_r1 p) (dl_r2 p) (dl_r3 p) (dl_r4 p) (dl_r5 p) (dl_r6 p) (dl_r7 p)
                                 (dl_r8 p) (dl_r9 p) _ ents rest i)|].
      1: lia. 1: exact B1. 1: exact B2. 1: exact ((dl_drec p) j Σk rest m DM El). 1: exact QB. 1: exact ST. 1: lia. 1: lia. 1: exact MI.
      intros ms' (t0' & t1' & t2' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MU & WM & MI' & DM' & QB' & ST').
      exists t0', t1', t2', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'. split; [reflexivity|]. split; [|exact QB'].
      pose proof HWP as (_ & _ & Hlive & _ & _ & _ & _ & Hdep & _).
      exact ((dl_mem_step p HLO HLO2 HSP HG0) j Σk rest rest m m' [] DM HG (proj1 HS) Hlive Hdep (hqb_of_wfP _ _ HWP) (Forall_nil _) MU WM MI' ST' DM').
    + apply dl_cps_ex. intros Σk' (HWP' & HS' & Hib').
      pose proof (proj1 HS') as (El' & _).
      exact (IH j Σk' b ib ents (S i) rest ltac:(lia) HWP' HS' Hib' ltac:(rewrite El', <- El; exact Eb)).
Qed.

Lemma dl_from_Q0P : forall j Σk b ib ents rest, ents <> [] -> rt_wfP Σk ((b, ents) :: rest) -> dl_sigP p Σk ->
  nth_error (r_st (pr Σk 24)) ib = Some CkBatch -> b = p_abeg (l_SB (lay Σk)) 24 ib ->
  cps asegs (ASTA RTA Σk PMc (dl_Q p j b ents 0 rest Σk))
    (fun cf => exists Σk' : rtsA, ASTA RTA Σk' PMc (dl_B p j rest Σk') cf /\ (rt_wfP Σk' rest /\ dl_sigP p Σk')).
Proof using MST HLO HLO2 HSP HG0 ITEMP BATCHP.
  intros j Σk b ib ents rest Hne HWP HS Hib Eb. pose proof (proj1 HS) as (El & _).
  destruct ents as [|e es]; [congruence|].
  eapply (cps_seq asegs); [exact (ITEMP j Σk b ib (e :: es) 0 rest ltac:(cbn; lia) HWP HS Hib Eb)|].
  apply dl_cps_ex. intros Σk' (HWP' & HS' & Hib'). pose proof (proj1 HS') as (El' & _).
  exact (dl_from_NP (length es) j Σk' b ib (e :: es) 0 rest ltac:(cbn; lia) HWP' HS' Hib' ltac:(rewrite El', <- El; exact Eb)).
Qed.

Lemma dl_from_BP : forall j rest Σk, rt_wfP Σk rest -> dl_sigP p Σk -> cps asegs (ASTA RTA Σk PMc (dl_B p j rest Σk)) FIN.
Proof using MST HLO HLO2 HSP HG0 ITEMP BATCHP.

  intros j. induction rest as [|[b ents] rest IH]; intros Σk HWP HS; pose proof (proj1 HS) as (El & _);
    pose proof (geo_of_wfP _ _ HWP) as HG; pose proof HWP as (_ & _ & Hlive & _ & _ & _ & _ & Hdep & _);
    pose proof (dl_nums p HLO HLO2 HSP HG0) as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9).
  -
    eapply (cps_seq asegs).
    + apply (dl_evt Σk PMc _ (dl_R p Σk) MST).
      intros ms (ra0 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s4 & s6 & s7 & s8 & s9 & t3 & t4 & t5 & t6 & m & -> & DM).
      pose proof DM as (A & MI & ST & WM0 & RP & _).
      eapply evt_mono; [apply (drec_loop_ret_spec ra0 (dl_gp p) (Z_to_bv 64 tpA) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s6 s7 s8 s9
                                 (dl_s10 p) (dl_s11 p) t3 t4 t5 t6 (dl_F p) (dl_fc p) m C SB lo (T + 208) (usp - 2128) j
                                 (Z_to_bv 64 0x37df0) (dl_r0 p) (dl_r1 p) (dl_r2 p) (dl_r3 p) (dl_r4 p) (dl_r5 p) (dl_r6 p) (dl_r7 p)
                                 (dl_r8 p) (dl_r9 p))|].
      1: exact ((dl_drec p) j Σk [] m DM El). 1: exact ST. 1: lia. 1: exact N4. 1: exact N6. 1: exact MI.
      intros ms' (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MU & WM & MI' & QR' & ST').
      exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'. split; [reflexivity|].
      assert (HL : l_ACEIL (lay Σk) <= lo) by (rewrite El; exact N9).
      split; [exact (artc_stk Σk m m' [] lo (C + 32) HG HL (Forall_nil _) A Hdep (hqb_of_wfP _ _ HWP) MU WM)|].
      split; [exact MI'|]. split; [exact ST'|].

      split; [destruct WM0 as (G & WG & HGg & HGf); exists G; split; [exact (wmono_out_wmono G _ m m' WG WM) | split; [exact HGg | exact (RT_drain_fsb.dl_fsbk_nil p G m m' HGf MU)]]|]. split; [|exact QR'].
      pose proof (client_stk Σk m m' [] lo (C + 32) HG HL ltac:(lia) (Forall_nil _) Hlive MU) as RP'.
      pose proof (proj1 HS) as (_ & Elv & Efr & _). rewrite Elv, Efr in RP'.
      intros a Ha. rewrite (RP' a Ha). exact (RP a Ha).
    + intros T0 cf Hcf Hk. apply Hk. exists Σk. split; [exact Hcf | split; [exact HWP | exact HS]].
  - destruct (dl_batch_of Σk b ents rest HWP) as (ib & Hib & Eb).
    pose proof ((dl_bslot p HLO HLO2 HSP HG0) Σk ib HG El Hib) as (B1 & B2 & B3 & B4).
    assert (QW : qwf SB ((b, ents) :: rest)) by (pose proof (qwf_of_wfP _ _ HWP) as X; rewrite El in X; exact X).
    assert (QB : RT_state.qbytes ((b, ents) :: rest) <= 2 ^ 40) by (destruct HWP as (_ & _ & _ & _ & (_ & _ & X & _) & _); exact X).
    rewrite qbytes_eq in QB.
    destruct ents as [|e es].
    +
      eapply (cps_seq asegs); [| eapply (cps_seq asegs); [exact (BATCHP j Σk b ib [] rest HWP HS Hib Eb)|]].
      * apply (dl_evt Σk PMc _ _ MST).
        intros ms (ra0 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s4 & s6 & s7 & s8 & s9 & t3 & t4 & t5 & t6 & m & -> & DM).
        pose proof DM as (_ & MI & ST & _).
        eapply evt_mono; [apply (drec_loop_deal_spec ra0 (dl_gp p) (Z_to_bv 64 tpA) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s6 s7 s8 s9
                                   (dl_s10 p) (dl_s11 p) t3 t4 t5 t6 (dl_F p) (dl_fc p) m (l_ACEIL (lay Σ0)) C SB lo (T + 208) (usp - 2128)
                                   j (Z_to_bv 64 0x37df0) (dl_r0 p) (dl_r1 p) (dl_r2 p) (dl_r3 p) (dl_r4 p) (dl_r5 p) (dl_r6 p)
                                   (dl_r7 p) (dl_r8 p) (dl_r9 p) b rest)|].
        1: exact QW. 1: lia. 1: exact N2. 1: lia. 1: exact ((dl_drec p) j Σk _ m DM El). 1: exact ST. 1: exact N3. 1: lia. 1: lia. 1: exact MI.
        intros ms' (t0' & t1' & t2' & a4' & a5' & a6' & a7' & s6' & s7' & s8' & s9' & t3' & t4' & t5' & t6' & m' & -> & MU & WM & MI' & DM' & QB' & ST').
        exists t0', t1', t2', a4', a5', a6', a7', s6', s7', s8', s9', t3', t4', t5', t6', m'. split; [reflexivity|]. split; [|exact QB'].
        exact ((dl_mem_step p HLO HLO2 HSP HG0) j Σk _ rest m m' [(C, C + 32)] DM HG (proj1 HS) Hlive Hdep (hqb_of_wfP _ _ HWP)
                 ltac:(repeat constructor; cbn [fst snd]; lia) MU WM MI' ST' DM').
      * apply dl_cps_ex. intros Σk' (HWP' & HS'). exact (IH Σk' HWP' HS').
    +
      eapply (cps_seq asegs); [| eapply (cps_seq asegs); [exact (dl_from_Q0P j Σk b ib (e :: es) rest ltac:(discriminate) HWP HS Hib Eb)|]].
      * apply (dl_evt Σk PMc _ _ MST).
        intros ms (ra0 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s4 & s6 & s7 & s8 & s9 & t3 & t4 & t5 & t6 & m & -> & DM).
        pose proof DM as (_ & MI & ST & _).
        eapply evt_mono; [apply (drec_loop_qcb_spec ra0 (dl_gp p) (Z_to_bv 64 tpA) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s6 s7 s8 s9
                                   (dl_s10 p) (dl_s11 p) t3 t4 t5 t6 (dl_F p) (dl_fc p) m C SB lo (T + 208) (usp - 2128)
                                   j (Z_to_bv 64 0x37df0) (dl_r0 p) (dl_r1 p) (dl_r2 p) (dl_r3 p) (dl_r4 p) (dl_r5 p) (dl_r6 p)
                                   (dl_r7 p) (dl_r8 p) (dl_r9 p) b (e :: es) rest)|].
        1: discriminate. 1: exact QW. 1: lia. 1: exact N1. 1: exact ((dl_drec p) j Σk _ m DM El). 1: exact ST. 1: exact N3. 1: lia. 1: lia. 1: exact MI.
        intros ms' (t0' & t1' & t2' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MU & WM & MI' & DM' & QB' & ST').
        exists t0', t1', t2', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'. split; [reflexivity|]. split; [|exact QB'].
        exact ((dl_mem_step p HLO HLO2 HSP HG0) j Σk _ rest m m' [(C, C + 32)] DM HG (proj1 HS) Hlive Hdep (hqb_of_wfP _ _ HWP)
                 ltac:(repeat constructor; cbn [fst snd]; lia) MU WM MI' ST' DM').
      * apply dl_cps_ex. intros Σk' (HWP' & HS'). exact (IH Σk' HWP' HS').
Qed.

End DLoopP.
