(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* item_sec_okP: a secondary quarantine item over dl_sigP (the item unmaps one secondary chunk, so the runtime
   maps after it are among the maps before it). *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Mem
  ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr Asan.Lib.ImageA
  ubsan_halts.Lib.Exec Asan.Lib.RzCPS ubsan_halts.Lib.MState ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes
  ubsan_halts.Lib.PropExec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmkeep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sys_stmtK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.R_sizeclass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_glue_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_thread.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_poison.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_depot_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_quar_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_qrec_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_qrecycle.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_qdorec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_qcbrec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_mmapordie.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_flushshadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_secdealloc_p3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_trans.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freelift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_geo0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freestate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sys_stmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_led.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_geo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_ldefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_loop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_istmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_itemp.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_facts0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freeA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_malsec_rev.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_dsec_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_dsec_art2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_dsec_runA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_dsec_ret.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_dsec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_drain_istmtP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_mapsP.

Lemma rtm_incl_recs_len : forall (Σ : rtsA) (k : nat) (X : list (word * word)), (k < length (sec Σ))%nat ->
  incl (rt_maps Σ) X -> incl (rt_maps (recs Σ k)) X.
Proof.
  intros Σ k X Hlt H y Hy. apply H. unfold rt_maps in *.
  assert (El : lay (recs Σ k) = lay Σ) by exact (proj1 (recs_fields Σ k)).
  assert (Es : sec (recs Σ k) = swap_remove k (sec Σ)) by reflexivity.
  rewrite El, Es in Hy. apply in_app_or in Hy. apply in_or_app. destruct Hy as [Hy|Hy]; [left|right; exact Hy].
  apply in_map_iff in Hy. destruct Hy as (s' & <- & Hs'). apply in_map.
  apply (proj1 (in_rev _ _)). apply (proj2 (in_rev _ _)) in Hs'.
  exact (swap_remove_incl k (sec Σ) s' Hlt Hs').
Qed.

Lemma rtm_incl_recs : forall (Σ : rtsA) (k : nat) (s : secst) (X : list (word * word)), nth_error (sec Σ) k = Some s ->
  incl (rt_maps Σ) X -> incl (rt_maps (recs Σ k)) X.
Proof.
  intros Σ k s X Hk H. apply (rtm_incl_recs_len Σ k X); [|exact H].
  apply nth_error_Some. rewrite Hk. discriminate.
Qed.

Section ISecP.
Variable p : dlp.
Hypothesis MN : munmap_nodeK.
Hypothesis AN : madvise_nodeK.
Hypothesis HOK : dl_ok p.
#[local] Notation PMc := (dl_PMc p).

Theorem item_sec_okP : item_sec_stmtP p.
Proof using MN AN HOK.

  intros j Σk b ib ents i rest k s Hi HWP HS Hib Eb Hk Hq Hent.
  pose proof HOK as (FDO & MST & HLO & HLO2 & HSP & HG0).
  pose proof (proj1 HS) as (El & Elv & Efr & Ecr & Eql & Einit).
  assert (Esk : skipn i ents = (s_mb s + 6128, s_n s) :: skipn (S i) ents)
    by (rewrite (skipn_nth_cons ents i (0, 0) Hi), Hent; reflexivity).
  assert (HWPc : rt_wfP Σk ((b, (s_mb s + 6128, s_n s) :: skipn (S i) ents) :: rest)) by (rewrite <- Esk; exact HWP).
  pose proof (rt_wfP_recs Σk b _ _ (skipn (S i) ents) rest k s HWPc Hk Hq eq_refl eq_refl) as HWP'.
  eapply (cps_conseq asegs); [| intros cf Hcf; exact Hcf |].
  2:{ intros cf Hcf. exists (recs Σk k). split; [exact Hcf|]. split; [exact HWP'|].
      pose proof (recs_fields Σk k) as (X1 & X2 & _ & X4 & _ & _ & _ & X8 & _ & _ & X11 & X12 & X13).
      split; [split; [|exact (rtm_incl_recs Σk k s _ Hk (proj2 HS))]; split; [rewrite X1; exact El|]; split; [rewrite X12; exact Elv|]; split; [rewrite X13; exact Efr|];
              split; [rewrite X11; exact Ecr|]; split; [rewrite X8; exact Eql | rewrite X4; exact Einit]|].
      rewrite X2. exact Hib. }
  apply cps_pointwise. intros ms (t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m & -> & DM & QB).
  rewrite Hent. cbn [fst].
  change (MS (mkR (Z_to_bv 64 0x37b98) (Z_to_bv 64 (dl_usp p - 2288 - 112)) (dl_gp p) (Z_to_bv 64 tpA) t0 t1 t2 (Z_to_bv 64 (dl_usp p - 2288))
                  (Z_to_bv 64 INST) (Z_to_bv 64 (dl_usp p - 2288 - 104)) (Z_to_bv 64 (s_mb s + 6128)) a2 a3 a4 a5 a6 a7
                  (Z_to_bv 64 788696) (Z_to_bv 64 789320) (Z_to_bv 64 b) (Z_to_bv 64 (2^37)) (Z_to_bv 64 (Z.of_nat (length ents)))
                  (Z_to_bv 64 (b + 152 + 8 * Z.of_nat i)) (Z_to_bv 64 (Z.of_nat (length ents) + 16)) (Z_to_bv 64 (16 + Z.of_nat i))
                  (dl_s10 p) (dl_s11 p) t3 t4 t5 t6)
              (dl_F p) (Z_to_bv 64 qcbrec_entry) (dl_fc p) None m (seg_rom asegs))
    with (ds_ms p b ents i s m t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6).

  apply (cps_seq asegs _ (ASTA RTA Σk PMc (svc_mad p b ents i Σk k s m))).
  { apply (dl_evt Σk PMc _ _ MST). intros ms0 <-.
    exact (ds_run1 p j b ib ents i rest Σk k s m t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 HOK HWP (proj1 HS) Hk Hq DM QB Hib Eb). }
  apply (cps_seq asegs _ (ASTA RTA Σk PMc (fun ms => exists ms0, svc_mad p b ents i Σk k s m ms0 /\ ms = nretA ms0 (mad_eff s)))).
  2:{ apply (cps_seq asegs _ (ASTA RTA Σk PMc (svc_mun p j b ents i rest Σk k s))).
      - apply (dl_evt Σk PMc _ _ MST). intros ms (ms0 & Hms0 & ->).
        exact (ds_run2 p j b ib ents i rest Σk k s m HOK HWP (proj1 HS) Hk Hq DM QB Hib Eb ms0 Hms0).
      - exact (ds_mun p MN HOK j Σk b ib ents i rest k s HWP (proj1 HS) Hib Eb Hk Hq). }

  pose proof (geo_of_wfP _ _ HWP) as HG.
  pose proof HWP as (HL & _).
  pose proof (ds_mad_geo Σk k s HG Hk) as (R1 & R2 & R3 & R5 & R6).
  apply (AN Σk PMc (svc_mad p b ents i Σk k s m) (fun ms => exists ms0, svc_mad p b ents i Σk k s m ms0 /\ ms = nretA ms0 (mad_eff s))
           (pbeg (shad (s_mb s))) (pend (shad (s_mb s + smsz (s_n s)))) FDO MST HL R1 R2 R3 R5 R6).
  intros ms Hms. pose proof Hms as (t0' & t1' & t2' & a4' & a5' & a6' & t3' & t4' & t5' & t6' & mA & ws & lst & muw & mudw & -> & _).
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  eexists. split; [exact Hms | reflexivity].
Qed.

End ISecP.
